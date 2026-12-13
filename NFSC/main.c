#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <objbase.h>
#include <stdio.h>
#include <stdarg.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <math.h>

#ifndef _M_IX86
#error "Build this as 32-bit (x86)."
#endif

static FILE* g_log;

static void Log(const char* fmt, ...)
{
    va_list ap;
    if (!g_log) g_log = fopen("dinput8_fix.log", "w");
    if (!g_log) return;
    va_start(ap, fmt);
    vfprintf(g_log, fmt, ap);
    va_end(ap);
    fputc('\n', g_log);
    fflush(g_log);
}

#define MAX_PAT 128

static int ParsePattern(const char* s, int* out)
{
    int n = 0;
    while (*s && n < MAX_PAT) {
        char* end;
        if (*s == ' ') { s++; continue; }
        if (*s == '?') {
            out[n++] = -1;
            s++;
            if (*s == '?') s++;
        }
        else {
            long v = strtol(s, &end, 16);
            if (end == s) return 0;
            out[n++] = (int)v;
            s = end;
        }
    }
    return n;
}

static uint8_t* FindPattern(const char* pattern, int nth)
{
    int pat[MAX_PAT];
    int plen = ParsePattern(pattern, pat);
    uint8_t* base = (uint8_t*)GetModuleHandleW(NULL);
    IMAGE_NT_HEADERS* nt = (IMAGE_NT_HEADERS*)(base + ((IMAGE_DOS_HEADER*)base)->e_lfanew);
    uint8_t* end = base + nt->OptionalHeader.SizeOfImage;
    uint8_t* p = base;

    if (plen == 0) return NULL;
    while (p < end) {
        MEMORY_BASIC_INFORMATION mbi;
        uint8_t* rbeg, * rend, * q;
        if (!VirtualQuery(p, &mbi, sizeof(mbi))) break;
        rbeg = (uint8_t*)mbi.BaseAddress;
        rend = rbeg + mbi.RegionSize;
        p = rend;
        if (mbi.State != MEM_COMMIT) continue;
        if (mbi.Protect & (PAGE_NOACCESS | PAGE_GUARD)) continue;
        for (q = rbeg; q + plen <= rend; q++) {
            int i;
            for (i = 0; i < plen; i++)
                if (pat[i] >= 0 && q[i] != (uint8_t)pat[i]) break;
            if (i == plen && nth-- == 0) return q;
        }
    }
    return NULL;
}

#define NEED(var, pat, nth) \
    do { \
        (var) = FindPattern(pat, nth); \
        if (!(var)) { Log("%s: pattern not found: %s", __FUNCTION__, pat); return; } \
    } while (0)

static void Patch(void* addr, const void* data, size_t len)
{
    DWORD old;
    VirtualProtect(addr, len, PAGE_EXECUTE_READWRITE, &old);
    memcpy(addr, data, len);
    VirtualProtect(addr, len, old, &old);
    FlushInstructionCache(GetCurrentProcess(), addr, len);
}

static uint8_t* BranchDest(const uint8_t* call)
{
    return (uint8_t*)call + 5 + *(const int32_t*)(call + 1);
}

static void WriteJmp(uint8_t* at, void* to, int len)
{
    uint8_t code[32];
    memset(code, 0x90, sizeof(code));
    code[0] = 0xE9;
    *(int32_t*)(code + 1) = (int32_t)((uint8_t*)to - (at + 5));
    Patch(at, code, len);
}

static uint8_t* HookCall(uint8_t* call, void* hook)
{
    uint8_t* orig = BranchDest(call);
    int32_t rel = (int32_t)((uint8_t*)hook - (call + 5));
    Patch(call + 1, &rel, sizeof(rel));
    return orig;
}

static BOOL HookIAT(const char* dll, const char* func, void* hook, void** orig)
{
    uint8_t* base = (uint8_t*)GetModuleHandleW(NULL);
    IMAGE_NT_HEADERS* nt = (IMAGE_NT_HEADERS*)(base + ((IMAGE_DOS_HEADER*)base)->e_lfanew);
    IMAGE_DATA_DIRECTORY dir = nt->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_IMPORT];
    IMAGE_IMPORT_DESCRIPTOR* imp;
    HMODULE mod = GetModuleHandleA(dll);
    void* want = mod ? (void*)GetProcAddress(mod, func) : NULL;

    if (!dir.VirtualAddress || !want) return FALSE;
    for (imp = (IMAGE_IMPORT_DESCRIPTOR*)(base + dir.VirtualAddress); imp->Name; imp++) {
        IMAGE_THUNK_DATA* funcs;
        if (_stricmp((const char*)(base + imp->Name), dll) != 0) continue;
        for (funcs = (IMAGE_THUNK_DATA*)(base + imp->FirstThunk); funcs->u1.Function; funcs++) {
            if ((void*)funcs->u1.Function != want) continue;
            *orig = want;
            Patch(&funcs->u1.Function, &hook, sizeof(hook));
            return TRUE;
        }
    }
    return FALSE;
}


typedef struct { uint32_t efl, edi, esi, ebp, esp, ebx, edx, ecx, eax; } Regs;
typedef void(__cdecl* MidFn)(Regs*);

static uint8_t* Alloc(size_t n)
{
    return (uint8_t*)VirtualAlloc(NULL, n, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE);
}

static uint8_t* Tail(const uint8_t* src, int len)
{
    uint8_t* m = Alloc(len + 5);
    memcpy(m, src, len);
    m[len] = 0xE9;
    *(int32_t*)(m + len + 1) = (int32_t)((src + len) - (m + len + 5));
    return m;
}

static void HookMid(uint8_t* at, int len, MidFn fn, int keep)
{
    uint8_t* m = Alloc(64), * c = m;

    *c++ = 0x60; *c++ = 0x9C; *c++ = 0x89; *c++ = 0xE0; *c++ = 0x50;
    *c++ = 0xE8;
    *(int32_t*)c = (int32_t)((uint8_t*)fn - (c + 4));
    c += 4;
    *c++ = 0x83; *c++ = 0xC4; *c++ = 0x04; *c++ = 0x9D; *c++ = 0x61;
    if (keep) {
        memcpy(c, at, len);
        c += len;
    }
    *c++ = 0xE9;
    *(int32_t*)c = (int32_t)((at + len) - (c + 4));
    WriteJmp(at, m, len);
}

static void Repoint(uint8_t* operand, const void* target)
{
    Patch(operand, &target, sizeof(target));
}

static void Nop(uint8_t* at, int len)
{
    uint8_t n[16];
    memset(n, 0x90, sizeof(n));
    Patch(at, n, len);
}

static void Byte(uint8_t* at, uint8_t v)
{
    Patch(at, &v, 1);
}

static void SetFloat(void* dst, float v)
{
    if (dst) Patch(dst, &v, sizeof(v));
}

static LONGLONG g_qpcFreq;

static LONGLONG QpcNow(void)
{
    LARGE_INTEGER n;
    QueryPerformanceCounter(&n);
    return n.QuadPart;
}

static void** g_pDevice;

static void* Device(void)
{
    return g_pDevice ? *g_pDevice : NULL;
}

static int   g_w, g_h;
static float g_wsOffset = 120.0f;
static int   g_updateHud, g_hudReady, g_projReady;

static float GetAspect(void)
{
    return g_w > 0 && g_h > 0 ? (float)g_w / (float)g_h : 16.0f / 9.0f;
}

static float* p_hudScale, * p_worldMap, * p_feHud, * p_route, * p_pip, * p_pos[6];
static float* p_cursor, * p_blur;
static float g_rainX = 1.0f;

static void OnResChange(int w, int h)
{
    float aspect, scale, pos;
    int i;

    if (w <= 0 || h <= 0) return;
    g_w = w;
    g_h = h;
    aspect = (float)w / (float)h;
    g_rainX = (0.75f / aspect) * (4.0f / 3.0f);

    if (g_projReady) {
        SetFloat(p_cursor, 480.0f * aspect);
        SetFloat(p_blur, (1.0f / 640.0f) * ((4.0f / 3.0f) / aspect));
    }
    if (!g_hudReady) return;

    scale = (1.0f / (float)w * ((float)h / 480.0f)) * 2.0f;
    pos = 640.0f / (640.0f * scale);
    g_wsOffset = (aspect * 480.0f - 640.0f) * 0.5f;
    SetFloat(p_hudScale, scale);
    SetFloat(p_worldMap, pos);
    SetFloat(p_feHud, pos);
    SetFloat(p_route, (pos - 320.0f) + 384.0f);
    SetFloat(p_pip, (((320.0f + g_wsOffset) / 320.0f) - 1.042f) / -2.0f);
    for (i = 0; i < 6; i++) SetFloat(p_pos[i], pos);
    g_updateHud = 1;
}

typedef void(__fastcall* QPM_t)(void*, void*, int, const char*, int);
typedef void* (__cdecl* FindObject_t)(const char*, int);
typedef void(__cdecl* GetCenter_t)(void*, float*, float*);
typedef void(__cdecl* SetCenter_t)(void*, float, float);

static QPM_t        g_origQPM;
static FindObject_t g_findObject;
static GetCenter_t  g_getCenter;
static SetCenter_t  g_setCenter;
static void** g_feInstance;

static void* s_group[2];
static float s_orig[2][2];
static int   s_have[2];

static void __fastcall QueuePackageMessage(void* inst, void* edx, int msg, const char* pkg, int a4)
{
    static const int hash[2] = { 0x1603009E, 0x5D0101F1 };
    int i;

    g_origQPM(inst, edx, msg, pkg, a4);
    for (i = 0; i < 2; i++) {
        void* obj = g_findObject(pkg, hash[i]);
        if (!obj) continue;
        if (obj != s_group[i]) { s_group[i] = obj; s_have[i] = 0; }
        if (!s_have[i]) { g_getCenter(obj, &s_orig[i][0], &s_orig[i][1]); s_have[i] = 1; }
        g_setCenter(obj, s_orig[i][0] + (i ? g_wsOffset : -g_wsOffset), s_orig[i][1]);
    }
}

static void(__fastcall* g_origSetWide)(void*, void*);
static uint8_t* g_miniLast;
static float    g_miniX;

static void __fastcall SetWideScreenMode(void* self, void* edx)
{
    uint8_t* s = (uint8_t*)self;
    uint8_t* mini = (uint8_t*)*(uint32_t*)(s + 820);

    if (mini && !s[833]) {
        g_miniLast = mini;
        g_miniX = *(float*)(mini + 180);
    }

    if (g_updateHud) {
        int wide = s[833];
        QueuePackageMessage(*g_feInstance, 0, wide ? 0x62ED04EC : 0x53EC068C, *(const char**)(s + 44), 0);
        if (mini) {
            uint32_t c;
            float x;
            if (mini != g_miniLast) { g_miniLast = mini; g_miniX = *(float*)(mini + 180); }
            x = g_miniX + (wide ? -g_wsOffset : 0.0f);
            *(float*)(mini + 180) = x;
            if ((c = *(uint32_t*)(mini + 144)) != 0) *(float*)(*(uint32_t*)(c + 44) + 28) = x;
            if ((c = *(uint32_t*)(mini + 140)) != 0) *(float*)(*(uint32_t*)(c + 44) + 28) = x;
        }
        g_updateHud = 0;
    }
    g_origSetWide(self, edx);
}

static void __cdecl MirrorFix(Regs* r)
{
    float s = (4.0f / 3.0f) / GetAspect();
    int i;
    for (i = 0; i < 4; i++) *(float*)(r->esi + i * 0x18) *= s;
}

static int g_loading;

static void __cdecl LoadingOn(Regs* r) { (void)r; g_loading = 1; }
static void __cdecl LoadingOff(Regs* r) { (void)r; g_loading = 0; }

static void DrawPillarboxes(void)
{
    typedef long(__stdcall* Clear_t)(void*, DWORD, const RECT*, DWORD, DWORD, float, DWORD);
    void* dev = Device();
    float pillar = (float)g_w * 0.5f * (1.0f - (16.0f / 9.0f) / GetAspect());
    RECT r[2];

    if (!dev || pillar <= 0.0f) return;
    r[0].left = 0;               r[0].top = 0;      r[0].right = (LONG)pillar;  r[0].bottom = g_h;
    r[1].left = g_w - (LONG)pillar; r[1].top = 0;   r[1].right = g_w;           r[1].bottom = g_h;
    ((Clear_t)(*(void***)dev)[43])(dev, 2, r, 1, 0xFF000000u, 1.0f, 0);
}

typedef struct { float x0, y0, x1, y1, z, u0, v0, u1, v1; } MovieQuad;

static uint32_t g_movieOrig, g_movieRet, g_movieTex;

static int IsPow2(int v)
{
    return v > 0 && (v & (v - 1)) == 0;
}

static void __cdecl MovieHook(uint32_t renderObject, MovieQuad* q)
{
    const float* m = (const float*)(renderObject + 0x30);
    float ow = fabsf(m[0]), oh = fabsf(m[5]), aspect = GetAspect();
    float contentAspect, crop = 0.0f, canvasW, boxW, boxH, width, height, halfX, halfY, v;
    int fw = *(int16_t*)(g_movieTex + 0x44), fh = *(int16_t*)(g_movieTex + 0x46);
    int full = ow >= 600.0f && oh >= 450.0f;

    if (ow < 1.0f || oh < 1.0f) return;
    if (fw <= 0 || fh <= 0 || fw > 8192 || fh > 8192) { fw = 1024; fh = 512; }

    if (IsPow2(fw) && IsPow2(fh)) {
        contentAspect = full ? 4.0f / 3.0f : ow / oh;
        if (fw == fh * 2) {
            crop = 0.125f;
            contentAspect /= 1.0f - 2.0f * crop;
        }
    }
    else {
        contentAspect = (float)fw / (float)fh;
    }

    canvasW = 480.0f * aspect > 640.0f ? 480.0f * aspect : 640.0f;
    boxW = full ? canvasW : ow;
    boxH = full ? canvasW / aspect : oh;
    width = boxW;
    height = boxW / contentAspect;
    if (height > boxH) {
        height = boxH;
        width = boxH * contentAspect;
    }

    halfX = 0.5f * width / ow;
    halfY = 0.5f * height / oh;
    q->x0 = -halfX;
    q->y0 = -halfY;
    q->x1 = halfX;
    q->y1 = halfY;
    v = q->v1 - q->v0;
    q->v0 += v * crop;
    q->v1 -= v * crop;

    if (full) {
        typedef long(__stdcall* Clear_t)(void*, DWORD, const void*, DWORD, DWORD, float, DWORD);
        void* dev = Device();
        if (dev) ((Clear_t)(*(void***)dev)[43])(dev, 0, NULL, 1, 0xFF000000u, 1.0f, 0);
    }
}

static __declspec(naked) void MovieStub(void)
{
    __asm {
        pushad
        pushfd
        lea eax, [esp + 36]
        push eax
        push ebx
        call MovieHook
        add esp, 8
        popfd
        popad
        call dword ptr[g_movieOrig]
        jmp dword ptr[g_movieRet]
    }
}

static void ApplyWidescreenHud(void)
{
    uint8_t* p, * q;
    int i;

    NEED(p, "D8 0D ? ? ? ? D8 25 ? ? ? ? D9 5C 24 20 D9 46 04 D8 0D ? ? ? ? D8 25 ? ? ? ? D9 E0", 0);
    p_hudScale = *(float**)(p + 2);
    NEED(p, "D8 05 ? ? ? ? 89 44 24 18 D9 44 24 18", 0);
    p_worldMap = *(float**)(p + 2);
    NEED(p, "D8 25 ? ? ? ? 8D 46 34 50 D9 5C 24 20", 0);
    p_feHud = *(float**)(p + 2);
    NEED(p, "D8 05 ? ? ? ? D9 5C 24 7C D9 86 B8 00 00 00 D8 05 ? ? ? ? D9 9C 24 80 00 00 00", 0);
    p_route = *(float**)(p + 2);
    NEED(p, "68 ? ? ? ? 52 E8 ? ? ? ? A1 ? ? ? ? ? ? 83 C4", 0);
    p_pip = (float*)(p + 1);
    for (i = 0; i < 4; i++) {
        NEED(p, "C7 ? ? ? ? 00 00 00 00 A0 43 C7 ? ? ? ? 00 00 00 00 70 43", i);
        p_pos[i] = (float*)(p + 7);
    }
    for (i = 0; i < 2; i++) {
        NEED(p, "C7 ? ? ? 00 00 A0 43 C7 ? ? ? 00 00 70 43", i);
        p_pos[4 + i] = (float*)(p + 4);
    }

    NEED(p, "0F 95 C1 3A C1 75 2B 8B 0D ? ? ? ? 3B CE", 0);
    Byte(p + 1, 0x94);
    NEED(p, "0F 95 C0 3A C8 0F 84 C7 00 00 00 84 C0 88 86 41 03 00 00", 0);
    Byte(p + 1, 0x94);
    NEED(p, "74 07 68 ? ? ? ? EB 05 68 ? ? ? ? E8 ? ? ? ? 8B ? ? ? ? ? 8B E8 8B 03 83 C4 04", 0);
    Byte(p, 0x75);
    NEED(p, "74 07 68 ? ? ? ? EB 05 68 ? ? ? ? E8 ? ? ? ? 8B ? ? ? ? ? 89 44 24 14 8B 03 83 C4 04", 0);
    Byte(p, 0x75);

    NEED(p, "68 CD CC 8C 3E 68 33 33 33 3F 8D 54 24 10 68 F4 FD D4 3C 52", 0);
    SetFloat(p + 1, 0.28f);
    SetFloat(p + 15, -0.165f);

    NEED(p, "D9 5E 4C 89 46 5C 5E 5B C3", 0);
    HookMid(p + 6, 5, MirrorFix, 1);

    NEED(p, "E8 ? ? ? ? 8B 46 ? 55 50 E8 ? ? ? ? 8A 44 24", 0);
    g_setCenter = (SetCenter_t)BranchDest(p);
    NEED(p, "E8 ? ? ? ? 8B 54 24 ? 8B 44 24 ? 52 50 56 E8 ? ? ? ? 83 C4 ? 5E C2 ? ? 8B 51", 0);
    g_getCenter = (GetCenter_t)BranchDest(p);
    NEED(p, "E8 ? ? ? ? 83 C4 ? 50 57 68 ? ? ? ? 8B CD", 0);
    g_findObject = (FindObject_t)BranchDest(p);

    NEED(p, "E8 ? ? ? ? 8B B6 ? ? ? ? 85 F6 0F 84 ? ? ? ? ? ? ? ? ? ? 8B 86", 0);
    NEED(q, "E8 ? ? ? ? 8B B6 ? ? ? ? 85 F6 74 ? ? ? ? ? ? ? 8B 86", 0);
    g_feInstance = *(void***)(p - 9);
    g_origQPM = (QPM_t)HookCall(p, (void*)QueuePackageMessage);
    HookCall(q, (void*)QueuePackageMessage);

    NEED(p, "E8 ? ? ? ? 8B 8E ? ? ? ? 41 0B FB", 0);
    q = BranchDest(p);
    g_origSetWide = (void(__fastcall*)(void*, void*))Tail(q, 8);
    WriteJmp(q, (void*)SetWideScreenMode, 8);

    NEED(p, "D8 25 ? ? ? ? D9 96 ? ? ? ? 74", 0);
    Repoint(p + 2, &g_wsOffset);
    NEED(p, "D8 05 ? ? ? ? D9 96 ? ? ? ? 74", 0);
    Repoint(p + 2, &g_wsOffset);

    NEED(p, "89 46 ? 89 4E ? 8B 0D ? ? ? ? 50", 0);
    HookMid(p, 6, LoadingOn, 1);
    NEED(p, "89 46 ? 8B 0D ? ? ? ? 50", 0);
    HookMid(p, 9, LoadingOff, 1);
    NEED(p, "88 5E ? 89 5E ? E8 ? ? ? ? 83 C4 ? E8", 0);
    HookMid(p, 6, LoadingOn, 1);
    NEED(p, "8B 46 ? 85 C0 C7 44 24 ? ? ? ? ? 74 ? 89 44 24", 0);
    HookMid(p, 5, LoadingOff, 1);

    NEED(p, "74 3C ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? 68 D1 BC D5 FF", 0);
    Byte(p, 0xEB);
    NEED(p, "74 6A 8B CE E8 ? ? ? ? 84 C0 75 5F 68 ? ? ? ? 68", 0);
    Nop(p, 2);
    NEED(p, "74 0D 68 ? ? ? ? E8 ? ? ? ? 5E 59 C3", 0);
    Nop(p, 2);

    NEED(p, "75 33 D9 44 24 14 D8 5C 24 08 DF E0 F6 C4 41", 0);
    Nop(p, 2);
    NEED(p, "7A 24 D9 44 24 18 D8 5C 24 04 DF E0", 0);
    Nop(p, 2);

    g_hudReady = 1;
    Log("widescreen HUD applied");
}

static void ApplyHudExtras(void)
{
    uint8_t* p, * q, * a;

    NEED(p, "FF 24 85 ? ? ? ? 8B 0D ? ? ? ? 8B 11 6A 00 FF 92 98 00 00 00", 0);
    NEED(q, "8B CE E8 ? ? ? ? 8B 0D ? ? ? ? 8B F1 E8", 0);
    a = *(uint8_t**)(p + 3);
    Repoint(a + 8, q);
}

static void ApplyMovieFit(void)
{
    uint8_t* p;

    NEED(p, "68 00 00 80 3F 68 00 00 00 3F 68 00 00 00 3F 68 00 00 00 BF 68 00 00 00 BF 8B CB E8 ? ? ? ? 8B CB C7 43 14", 0);
    g_movieTex = *(uint32_t*)(p + 37);
    g_movieOrig = (uint32_t)BranchDest(p + 27);
    g_movieRet = (uint32_t)(p + 32);
    WriteJmp(p + 27, (void*)MovieStub, 5);
}

static float g_fovPush, g_f1 = 1.0f, g_f2 = 0.375f, g_f3 = 1.0f;
static uint32_t g_fovBack;

static float __cdecl FovSelect(uint32_t view)
{
    if (view == 1 || view == 4) {
        g_f1 = 1.0f / (GetAspect() / (4.0f / 3.0f)) / 1.034482718f;
        g_f2 = 0.434665f;
        g_f3 = 1.225f;
    }
    else {
        g_f1 = 1.0f;
        g_f2 = 0.375f;
        g_f3 = 1.0f;
    }
    return view == 3 ? 0.925f : 1.0f;
}

static __declspec(naked) void FovStub(void)
{
    __asm {
        pushad
        push dword ptr[ebp + 8]
        call FovSelect
        add esp, 4
        fstp dword ptr[g_fovPush]
        popad
        mov eax, dword ptr[ebp + 8]
        fld dword ptr[g_fovPush]
        cmp eax, 1
        jmp dword ptr[g_fovBack]
    }
}

static uint32_t g_rainBack;

static __declspec(naked) void RainStub(void)
{
    __asm {
        fld dword ptr[esp + 8]
        fmul dword ptr[g_rainX]
        fadd dword ptr[esp + 0x10]
        jmp dword ptr[g_rainBack]
    }
}

static void ApplyProjection(void)
{
    uint8_t* p, * c;

    NEED(p, "DB 05 ? ? ? ? 8B 45 08 83 F8 01 DA 35 ? ? ? ? D9 5C 24 24", 0);
    g_fovBack = (uint32_t)(p + 18);
    WriteJmp(p, (void*)FovStub, 18);
    NEED(c, "D8 3D ? ? ? ? D9 5C 24 30 DB 44 24 20 D8 4C 24 2C", 0);
    Repoint(c + 2, &g_f1);
    NEED(c, "D8 0D ? ? ? ? E8 ? ? ? ? 8B E8 55 E8", 1);
    Repoint(c + 2, &g_f2);
    NEED(c, "D8 3D ? ? ? ? D9 5C 24 2C 8B 54 24 2C 52 50 55", 0);
    Repoint(c + 2, &g_f3);

    NEED(c, "D8 0D ? ? ? ? DA 74 24 18 E8 ? ? ? ? 89 46 04 EB 03", 0);
    p_cursor = *(float**)(c + 2);
    NEED(c, "D8 0D ? ? ? ? 8B 4C 24 14 8B 54", 0);
    p_blur = *(float**)(c + 2);

    NEED(c, "D9 44 24 08 D8 44 24 10 8B 4C 24 0C 8B 44 24 10 8B D1", 0);
    g_rainBack = (uint32_t)(c + 8);
    WriteJmp(c, (void*)RainStub, 8);

    g_projReady = 1;
    if (g_w > 0) OnResChange(g_w, g_h);
}

static uint32_t g_n768 = 768, g_n320 = 320;
static float g_f60 = 60.0f;

static int* g_flowState;

static void __cdecl ShadowGrid(Regs* r)
{
    float heights[4][4], ground;
    int row, col, rr, cc;

    if (*g_flowState == 3) return;
    ground = *(float*)(r->ebx + 0x13D4);
    for (row = 0; row < 4; row++)
        for (col = 0; col < 4; col++)
            heights[row][col] = *(float*)(r->esp + 0x158 + (row * 4 + col) * 16);
    for (row = 0; row < 4; row++) {
        for (col = 0; col < 4; col++) {
            float best = heights[row][col];
            for (rr = row > 0 ? row - 1 : 0; rr <= (row < 3 ? row + 1 : 3); rr++)
                for (cc = col > 0 ? col - 1 : 0; cc <= (col < 3 ? col + 1 : 3); cc++)
                    if (fabsf(heights[rr][cc] - ground) < 0.35f && heights[rr][cc] > best) best = heights[rr][cc];
            *(float*)(r->esp + 0x158 + (row * 4 + col) * 16) = best + 0.03f;
        }
    }
}

static void ApplyRenderingFixes(void)
{
    uint8_t* p, * q;

    NEED(p, "8B 15 ? ? ? ? D9 83 80 03 00 00", 0);
    g_flowState = *(int**)(p + 2);
    NEED(p, "8B 4D 14 D9 41 28 D9 E1 D9 05", 0);
    HookMid(p, 6, ShadowGrid, 1);

    NEED(p, "8B 0D ? ? ? ? B8 56 55 55 55 89 15 ? ? ? ? F7 E9", 1);
    Repoint(p + 2, &g_n768);
    NEED(p, "8B ? ? ? ? ? ? 50 FF ? ? 85 C0", 2);
    NEED(q, "8B ? ? ? ? ? ? 50 FF ? ? 85 C0", 3);
    Repoint(p + 2, &g_n320);
    Repoint(q + 2, &g_n320);
    NEED(p, "BA ? ? ? ? ? ? 85 FF 89 15", 0);
    {
        uint32_t v = 240;
        Patch(p + 1, &v, 4);
        Nop(p + 5, 2);
    }

    NEED(p, "D8 05 ? ? ? ? DC C0 E8 ? ? ? ? 85 C0 7F 04 33 C0", 0);
    Repoint(p + 2, &g_f60);
}

static int g_resW[6], g_resH[6];
static uint32_t g_resHash[6];
static wchar_t  g_resText[6][16];
static const int ORIG_RES[6][2] = { { 640, 480 },{ 800, 600 },{ 1024, 768 },{ 1280, 960 },{ 1280, 1024 },{ 1600, 1200 } };

static uint32_t BinHash(const char* s)
{
    uint32_t h = 0xFFFFFFFFu;
    while (*s) h = h * 33 + (uint8_t)*s++;
    return h;
}

typedef struct { int w, h, same; } ModeInfo;

static int CmpModeDesc(const void* a, const void* b)
{
    const ModeInfo* x = (const ModeInfo*)a, * y = (const ModeInfo*)b;
    if (x->same != y->same) return y->same - x->same;
    return y->w * y->h - x->w * x->h;
}

static int CmpModeAsc(const void* a, const void* b)
{
    const ModeInfo* x = (const ModeInfo*)a, * y = (const ModeInfo*)b;
    return x->w * x->h - y->w * y->h;
}

static void BuildResolutionList(void)
{
    ModeInfo all[256], pick[6];
    DEVMODEA dm;
    int n = 0, i, j, deskW, deskH, count = 0;
    float deskAspect;

    memset(&dm, 0, sizeof(dm));
    dm.dmSize = sizeof(dm);
    if (!EnumDisplaySettingsA(NULL, ENUM_CURRENT_SETTINGS, &dm)) {
        dm.dmPelsWidth = 1024;
        dm.dmPelsHeight = 768;
    }
    deskW = (int)dm.dmPelsWidth;
    deskH = (int)dm.dmPelsHeight;
    deskAspect = (float)deskW / (float)deskH;

    for (i = 0; n < 256; i++) {
        memset(&dm, 0, sizeof(dm));
        dm.dmSize = sizeof(dm);
        if (!EnumDisplaySettingsA(NULL, i, &dm)) break;
        if (dm.dmBitsPerPel < 32 || dm.dmPelsWidth < 640 || dm.dmPelsHeight < 480) continue;
        if ((int)dm.dmPelsWidth == deskW && (int)dm.dmPelsHeight == deskH) continue;
        if ((int)dm.dmPelsWidth * deskH > (int)dm.dmPelsHeight * deskW * 2) continue;
        if ((int)(dm.dmPelsWidth * dm.dmPelsHeight) > deskW * deskH) continue;
        for (j = 0; j < n; j++)
            if (all[j].w == (int)dm.dmPelsWidth && all[j].h == (int)dm.dmPelsHeight) break;
        if (j < n) continue;
        all[n].w = (int)dm.dmPelsWidth;
        all[n].h = (int)dm.dmPelsHeight;
        all[n].same = fabsf((float)all[n].w / (float)all[n].h - deskAspect) < 0.02f;
        n++;
    }
    qsort(all, n, sizeof(all[0]), CmpModeDesc);

    pick[count].w = deskW;
    pick[count].h = deskH;
    count++;
    for (i = 0; i < n && count < 6; i++) pick[count++] = all[i];
    while (count < 6) {
        pick[count] = pick[count - 1];
        count++;
    }
    qsort(pick, 6, sizeof(pick[0]), CmpModeAsc);

    for (i = 0; i < 6; i++) {
        char name[48];
        g_resW[i] = pick[i].w;
        g_resH[i] = pick[i].h;
        sprintf(name, "OPTIONS_PC_RES_%dX%d", g_resW[i], g_resH[i]);
        g_resHash[i] = BinHash(name);
        swprintf(g_resText[i], 16, L"%dx%d", g_resW[i], g_resH[i]);
        Log("resolution slot %d: %dx%d", i, g_resW[i], g_resH[i]);
    }
}

static void PatchResolutionSlot(uint8_t* fn, int ow, int oh, int nw, int nh)
{
    int i;
    for (i = 0; i < 24; i++) {
        if (fn[i] != 0xC7 || (fn[i + 1] & 0xC0) != 0) continue;
        if (*(int32_t*)(fn + i + 2) == ow) { Patch(fn + i + 2, &nw, 4); i += 5; }
        else if (*(int32_t*)(fn + i + 2) == oh) { Patch(fn + i + 2, &nh, 4); i += 5; }
    }
}

typedef void(__stdcall* GetRes_t)(int*, int*);
static GetRes_t g_origGetRes[2];

static void __stdcall GetResHook1(int* w, int* h)
{
    g_origGetRes[0](w, h);
    OnResChange(*w, *h);
}

static void __stdcall GetResHook2(int* w, int* h)
{
    g_origGetRes[1](w, h);
    OnResChange(*w, *h);
}

static char(__cdecl* g_origWideString)(wchar_t*, int, int);

static char __cdecl WideStringHook(wchar_t* out, int size, int hash)
{
    char r = g_origWideString(out, size, hash);
    int i, k;

    if (r || size <= 0) return r;
    for (i = 0; i < 6; i++) {
        if (g_resHash[i] != (uint32_t)hash) continue;
        for (k = 0; k < size - 1 && g_resText[i][k]; k++) out[k] = g_resText[i][k];
        out[k] = 0;
        return 1;
    }
    return r;
}

static void ApplyResolutions(void)
{
    uint8_t* getter[2], * site, * fn;
    int i, k;

    BuildResolutionList();

    for (i = 0; i < 2; i++) {
        uint32_t* table;
        NEED(getter[i], "A1 ? ? ? ? 83 F8 ? 0F 87 ? ? ? ? FF 24 85 ? ? ? ? 8B 44 24", i);
        table = *(uint32_t**)(getter[i] + 17);
        for (k = 0; k < 6; k++)
            PatchResolutionSlot((uint8_t*)table[k], ORIG_RES[k][0], ORIG_RES[k][1], g_resW[k], g_resH[k]);
    }

    NEED(site, "E8 ? ? ? ? 5F 5E 5B C2 ? ? 8B 4C 24 ? 57 51 8B CE E8 ? ? ? ? 5F 5E 5B C2 ? ? 8B 54 24 ? 57 52 8B CE E8 ? ? ? ? 5F 5E 5B C2 ? ? 8B 44 24 ? 57 50 8B CE E8 ? ? ? ? 5F 5E 5B C2 ? ? 5F", 0);
    fn = BranchDest(site);
    for (k = 0; k < 6; k++) {
        char name[48];
        uint32_t old;
        sprintf(name, "OPTIONS_PC_RES_%dX%d", ORIG_RES[k][0], ORIG_RES[k][1]);
        old = BinHash(name);
        for (i = 0; i < 0x80; i++)
            if (fn[i] == 0xC7 && *(uint32_t*)(fn + i + 2) == old) {
                Patch(fn + i + 2, &g_resHash[k], 4);
                break;
            }
        if (i == 0x80) Log("label hash %d not found", k);
    }

    NEED(site, "E8 ? ? ? ? 83 C4 ? 84 C0 74 ? 8D 54 24 ? 89 54 24", 0);
    fn = BranchDest(site);
    g_origWideString = (char(__cdecl*)(wchar_t*, int, int))Tail(fn, 7);
    WriteJmp(fn, (void*)WideStringHook, 7);

    for (i = 0; i < 2; i++) {
        g_origGetRes[i] = (GetRes_t)Tail(getter[i], 5);
        WriteJmp(getter[i], i ? (void*)GetResHook2 : (void*)GetResHook1, 5);
    }

    NEED(site, "89 1D ? ? ? ? 57 56", 0);
    Nop(site, 6);
    NEED(site, "89 35 ? ? ? ? 83 F8", 0);
    Nop(site, 6);
    Log("resolution list applied");
}

static float g_step = 1.0f / 60.0f, g_rate = 60.0f;
static float g_clockTicks = 1.0f, g_secPerTick = 1.0f / 3600.0f;
static uint8_t* g_stepImm[2];
static int g_refreshHz = 60;
static HANDLE g_timer;
static int g_pacing;
static LONGLONG g_nextFrame, g_lastQpc;
static float* g_bank;
static int* g_simActive, * g_online;
static double g_acc;
static float g_gateTime[2];
static LONGLONG g_gateLast;
static int g_gateDue[2] = { 1, 1 };

static void SetStep(int hz)
{
    int i;
    if (hz < 30) hz = 30;
    if (hz > 1000) hz = 1000;
    g_refreshHz = hz;
    g_step = 1.0f / (float)hz;
    g_rate = (float)hz;
    for (i = 0; i < 2; i++)
        if (g_stepImm[i]) Patch(g_stepImm[i], &g_step, 4);
}

static void WaitUntil(LONGLONG target)
{
    double seconds = (double)(target - QpcNow()) / (double)g_qpcFreq;
    const double spin = 0.0015;

    if (seconds > spin) {
        if (g_timer) {
            LARGE_INTEGER due;
            due.QuadPart = -(LONGLONG)((seconds - spin) * 10000000.0);
            if (SetWaitableTimer(g_timer, &due, 0, NULL, NULL, FALSE)) WaitForSingleObject(g_timer, INFINITE);
        }
        else {
            Sleep((DWORD)((seconds - spin) * 1000.0));
        }
    }
    while (QpcNow() < target) YieldProcessor();
}

static void __cdecl FrameHook(Regs* r)
{
    LONGLONG now = QpcNow(), period = (LONGLONG)((double)g_qpcFreq * g_step);

    (void)r;
    if (g_loading) DrawPillarboxes();
    if (g_gateLast) {
        float real = (float)((double)(now - g_gateLast) / (double)g_qpcFreq);
        static const float interval[2] = { 1.0f / 30.0f, 1.0f / 60.0f };
        int i;
        if (real > 0.1f) real = 0.1f;
        for (i = 0; i < 2; i++) {
            g_gateTime[i] += real;
            g_gateDue[i] = g_gateTime[i] >= interval[i];
            if (g_gateDue[i]) {
                g_gateTime[i] -= interval[i];
                if (g_gateTime[i] > interval[i]) g_gateTime[i] = interval[i];
            }
        }
    }
    g_gateLast = now;
    if (!g_pacing || now - g_lastQpc > g_qpcFreq / 10) return;
    if (g_nextFrame == 0 || now - g_nextFrame > period * 4) {
        g_nextFrame = now + period;
        return;
    }
    WaitUntil(g_nextFrame);
    g_nextFrame += period;
}

static void __cdecl ServiceHook(Regs* r)
{
    float* dt = (float*)(r->esp + 4);
    LONGLONG now = QpcNow();
    float d;
    int n;

    g_lastQpc = now;
    if (!*g_simActive || *dt <= 0.0f || (g_online && *g_online == 6)) return;
    d = *dt > 0.25f ? g_step : *dt;
    g_acc += d;
    n = (int)(g_acc * g_rate + 0.5);
    if (n > 8) { n = 1; g_acc = 0.0; }
    g_acc -= n * g_step;
    d = n ? n * g_step + g_step * 0.01f - *g_bank : 0.0f;
    *dt = d > 0.0f ? d : 0.0f;
}

static void(__cdecl* g_origAddXenon)(void*, void*, void*, void*, float);

static void __cdecl ContrailHook(void* a, void* b, void* c, void* d, float e)
{
    if (g_gateDue[0]) g_origAddXenon(a, b, c, d, e);
}

static void __cdecl SparkHook(void* a, void* b, void* c, void* d, float e)
{
    if (g_gateDue[1]) g_origAddXenon(a, b, c, d, e);
}

static void(__fastcall* g_origBlend)(void*, void*, void*);

static void __fastcall XenonBlend(void* self, void* edx, void* a2)
{
    typedef long(__stdcall* SetRS_t)(void*, DWORD, DWORD);
    void* dev = Device();

    g_origBlend(self, edx, a2);
    if (dev) ((SetRS_t)(*(void***)dev)[57])(dev, 19, 2);
}

static int g_camOff[3];

static void CamCount(Regs* r, int i)
{
    float* t = (float*)(r->esi + g_camOff[i]);
    *t -= *(float*)(r->esp + 8);
    if (*t == 0.0f) *t = -1.17549435e-38f;
}

static void __cdecl CamCount0(Regs* r) { CamCount(r, 0); }
static void __cdecl CamCount1(Regs* r) { CamCount(r, 1); }
static void __cdecl CamCount2(Regs* r) { CamCount(r, 2); }

static int(__fastcall* g_getBuffered)(void*, void*);
static int(__fastcall* g_getState)(void*, void*);

static int __fastcall WaitForAudio(void* reader, void* edx)
{
    DWORD start = GetTickCount();
    int b = g_getBuffered(reader, edx);

    while (b == 0) {
        if (g_getState(reader, edx) == 2 || GetTickCount() - start >= 5000) return g_getBuffered(reader, edx);
        SleepEx(1, TRUE);
        b = g_getBuffered(reader, edx);
    }
    return b;
}

static void ApplyFrameRate(void)
{
    uint8_t* p, * c;

    NEED(p, "64 A1 00 00 00 00 6A FF 68 ? ? ? ? 50 A1 ? ? ? ? 64 89 25 00 00 00 00 83 EC 18 56 57 33", 0);
    g_simActive = *(int**)(p + 15);
    g_bank = *(float**)(p + 0x27);
    NEED(c, "83 3D ? ? ? ? 06 75 0D E8 ? ? ? ? D8 6C 24 04", 0);
    g_online = *(int**)(c + 2);
    HookMid(p, 6, ServiceHook, 1);
    g_pacing = 1;
    Repoint(p + 0x31, &g_step);
    Repoint(p + 0x57, &g_rate);
    Repoint(p + 0x78, &g_step);

    NEED(c, "DB 44 24 08 D8 0D ? ? ? ? D8 05 ? ? ? ? E8 ? ? ? ? 89 44 24 0C DB 44 24 0C A1 ? ? ? ? 85 C0 D8 0D", 0);
    Repoint(c + 6, &g_clockTicks);
    Repoint(c + 0x26, &g_secPerTick);

    NEED(c, "C7 46 14 89 88 88 3C", 0);
    g_stepImm[0] = c + 3;
    NEED(c, "51 68 89 88 88 3C 8B C8 FF 52 04", 0);
    g_stepImm[1] = c + 2;
    NEED(c, "D9 46 1C 8B 46 24 83 F8 03 D8 0D ? ? ? ?", 0);
    Repoint(c + 11, &g_step);
    NEED(c, "83 C4 04 D9 46 14 42 D8 05 ? ? ? ?", 0);
    Repoint(c + 9, &g_step);

    SetStep(60);
    Log("frame rate applied");
}

static void ApplyEffectFixes(void)
{
    uint8_t* p, * c, * dev;
    int i;

    for (i = 0; i < 3; i++) {
        static MidFn fn[3] = { CamCount0, CamCount1, CamCount2 };
        NEED(c, "D9 86 ? ? 00 00 D8 1D ? ? ? ? DF E0 F6 C4 41 75 10 D9 86 ? ? 00 00 D8 64 24 08 D9 9E ? ? 00 00", 0);
        g_camOff[i] = *(int32_t*)(c + 0x13 + 2);
        HookMid(c + 0x13, 16, fn[i], 0);
    }

    NEED(dev, "A1 ? ? ? ? ? ? 83 C4 ? 50 FF 91", 0);
    g_pDevice = *(void***)(dev + 1);
    HookMid(dev, 5, FrameHook, 1);

    NEED(c, "8B 47 34 D9 5C 24 ? 8B 4F 30 83 C4 08 50 51 56 6A 00 E8", 0);
    g_origAddXenon = (void(__cdecl*)(void*, void*, void*, void*, float))HookCall(c + 18, (void*)ContrailHook);
    NEED(c, "68 00 00 80 3F 8D 4E 20 51 52 50 8B 46 40 50 E8", 0);
    HookCall(c + 15, (void*)SparkHook);
    NEED(c, "E8 ? ? ? ? 8B CE E8 ? ? ? ? 8B 5B", 0);
    g_origBlend = (void(__fastcall*)(void*, void*, void*))HookCall(c, (void*)XenonBlend);

    NEED(p, "8B 8E 80 01 00 00 3B CB 74 ? E8 ? ? ? ? 85 C0 7E ? FF 76 44", 0);
    NEED(c, "8B 8E 5C 01 00 00 E8 ? ? ? ? 83 F8 02 74 ? 8B 8E 5C 01 00 00", 0);
    g_getBuffered = (int(__fastcall*)(void*, void*))BranchDest(p + 10);
    g_getState = (int(__fastcall*)(void*, void*))BranchDest(c + 6);
    HookCall(p + 10, (void*)WaitForAudio);

    Log("effect fixes applied");
}

static uint32_t* g_presentParams;
static void(__cdecl* g_origBuildPresent)(int, int);

static int DesktopRefresh(void)
{
    DEVMODEA dm;

    memset(&dm, 0, sizeof(dm));
    dm.dmSize = sizeof(dm);
    if (EnumDisplaySettingsA(NULL, ENUM_CURRENT_SETTINGS, &dm) && dm.dmDisplayFrequency > 1) return (int)dm.dmDisplayFrequency;
    return 60;
}

static int PickRefresh(int w, int h)
{
    DEVMODEA dm;
    int i, best = 0;

    for (i = 0; ; i++) {
        memset(&dm, 0, sizeof(dm));
        dm.dmSize = sizeof(dm);
        if (!EnumDisplaySettingsA(NULL, i, &dm)) break;
        if ((int)dm.dmPelsWidth == w && (int)dm.dmPelsHeight == h && dm.dmBitsPerPel >= 32 && (int)dm.dmDisplayFrequency > best)
            best = (int)dm.dmDisplayFrequency;
    }
    return best;
}

static void __cdecl BuildPresentHook(int w, int h)
{
    g_origBuildPresent(w, h);
    if (g_presentParams[8] == 0) {
        int hz = PickRefresh(w, h);
        if (hz > 1) {
            g_presentParams[12] = (uint32_t)hz;
            SetStep(hz);
        }
        Log("present parameters: %dx%d fullscreen, refresh %d Hz", w, h, hz);
    }
    else {
        SetStep(DesktopRefresh());
        Log("present parameters: %dx%d windowed, refresh %d Hz", w, h, g_refreshHz);
    }
}

static void ApplyRefreshFix(void)
{
    uint8_t* p;

    NEED(p, "57 33 C0 B9 0E 00 00 00 BF ? ? ? ? F3 AB A1 ? ? ? ?", 0);
    g_presentParams = *(uint32_t**)(p + 9);
    g_origBuildPresent = (void(__cdecl*)(int, int))Tail(p, 8);
    WriteJmp(p, (void*)BuildPresentHook, 8);
}

static const char g_firstTime[] = "_FirstTime";

static void ApplyMisc(void)
{
    uint8_t* p;

    NEED(p, "68 ? ? ? ? F7 D8 52", 0);
    Repoint(p + 1, g_firstTime);
    NEED(p, "74 ? 5F B8 ? ? ? ? 5E 83 C4 ? C2", 0);
    Byte(p, 0xEB);

    NEED(p, "A0 ? ? ? ? 84 C0 74 34 A0 ? ? ? ? 84 C0 75 2B E8", 0);
    Byte(p + 7, 0xEB);
    NEED(p, "75 0B 8B 06 8B CE FF 50 14 3B D8", 0);
    Nop(p, 2);
}

static void Init(void)
{
    LARGE_INTEGER f;

    Log("init, base=%p", (void*)GetModuleHandleW(NULL));
    QueryPerformanceFrequency(&f);
    g_qpcFreq = f.QuadPart;
    g_timer = CreateWaitableTimerExW(NULL, NULL, 0x00000002, TIMER_ALL_ACCESS);
    ApplyFrameRate();
    ApplyEffectFixes();
    SetStep(DesktopRefresh());
    ApplyRefreshFix();
    ApplyResolutions();
    ApplyWidescreenHud();
    ApplyHudExtras();
    ApplyMovieFit();
    ApplyProjection();
    ApplyRenderingFixes();
    ApplyMisc();
}

static void (WINAPI* g_origGSTAFT)(LPFILETIME);

static void WINAPI GSTAFT_Hook(LPFILETIME ft)
{
    static LONG done = 0;
    g_origGSTAFT(ft);
    if (InterlockedExchange(&done, 1) == 0) Init();
}

typedef HRESULT(WINAPI* PFN_DirectInput8Create)(HINSTANCE, DWORD, REFIID, LPVOID*, LPUNKNOWN);
typedef HRESULT(WINAPI* PFN_DllCanUnloadNow)(void);
typedef HRESULT(WINAPI* PFN_DllGetClassObject)(REFCLSID, REFIID, LPVOID*);
typedef HRESULT(WINAPI* PFN_DllRegisterServer)(void);
typedef HRESULT(WINAPI* PFN_DllUnregisterServer)(void);
typedef LPCVOID(WINAPI* PFN_GetdfDIJoystick)(void);

static HMODULE g_real;
static PFN_DirectInput8Create  p_DirectInput8Create;
static PFN_DllCanUnloadNow     p_DllCanUnloadNow;
static PFN_DllGetClassObject   p_DllGetClassObject;
static PFN_DllRegisterServer   p_DllRegisterServer;
static PFN_DllUnregisterServer p_DllUnregisterServer;
static PFN_GetdfDIJoystick     p_GetdfDIJoystick;

static BOOL LoadRealDinput8(void)
{
    wchar_t path[MAX_PATH];
    UINT n = GetSystemDirectoryW(path, MAX_PATH);
    if (n == 0 || n > MAX_PATH - 16) return FALSE;
    wcscat(path, L"\\dinput8.dll");

    g_real = LoadLibraryW(path);
    if (!g_real) return FALSE;

    p_DirectInput8Create = (PFN_DirectInput8Create)GetProcAddress(g_real, "DirectInput8Create");
    p_DllCanUnloadNow = (PFN_DllCanUnloadNow)GetProcAddress(g_real, "DllCanUnloadNow");
    p_DllGetClassObject = (PFN_DllGetClassObject)GetProcAddress(g_real, "DllGetClassObject");
    p_DllRegisterServer = (PFN_DllRegisterServer)GetProcAddress(g_real, "DllRegisterServer");
    p_DllUnregisterServer = (PFN_DllUnregisterServer)GetProcAddress(g_real, "DllUnregisterServer");
    p_GetdfDIJoystick = (PFN_GetdfDIJoystick)GetProcAddress(g_real, "GetdfDIJoystick");
    return p_DirectInput8Create != NULL;
}

HRESULT WINAPI DirectInput8Create(HINSTANCE hinst, DWORD ver, REFIID riid, LPVOID* out, LPUNKNOWN outer)
{
    return p_DirectInput8Create ? p_DirectInput8Create(hinst, ver, riid, out, outer) : E_FAIL;
}
HRESULT WINAPI DllCanUnloadNow(void)
{
    return p_DllCanUnloadNow ? p_DllCanUnloadNow() : S_FALSE;
}
HRESULT WINAPI DllGetClassObject(REFCLSID c, REFIID r, LPVOID* ppv)
{
    return p_DllGetClassObject ? p_DllGetClassObject(c, r, ppv) : CLASS_E_CLASSNOTAVAILABLE;
}
HRESULT WINAPI DllRegisterServer(void)
{
    return p_DllRegisterServer ? p_DllRegisterServer() : E_FAIL;
}
HRESULT WINAPI DllUnregisterServer(void)
{
    return p_DllUnregisterServer ? p_DllUnregisterServer() : E_FAIL;
}
LPCVOID WINAPI GetdfDIJoystick(void)
{
    return p_GetdfDIJoystick ? p_GetdfDIJoystick() : NULL;
}

BOOL WINAPI DllMain(HINSTANCE inst, DWORD reason, LPVOID reserved)
{
    (void)reserved;
    if (reason == DLL_PROCESS_ATTACH) {
        DisableThreadLibraryCalls(inst);
        if (!LoadRealDinput8()) return FALSE;
        if (!HookIAT("kernel32.dll", "GetSystemTimeAsFileTime", (void*)GSTAFT_Hook, (void**)&g_origGSTAFT)) {
            Log("IAT hook failed, running Init() immediately");
            Init();
        }
    }
    else if (reason == DLL_PROCESS_DETACH) {
        if (g_real) FreeLibrary(g_real);
    }
    return TRUE;
}