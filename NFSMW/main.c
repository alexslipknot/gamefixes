#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <objbase.h>
#include <stdio.h>
#include <stdarg.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <wchar.h>
#include <math.h>

#ifndef _M_IX86
#error "Build this as 32-bit (x86)."
#endif

static const int CFG_ALL_RESOLUTIONS = 1;
static const int CFG_WIDESCREEN_HUD = 1;
static const int CFG_FMV_FILL = 1;
static const int CFG_FORCE_VSYNC_OFF = 0;
static const int CFG_FRAME_RATE = 1;
static const int CFG_FPS_LIMIT = -1;
static const int CFG_FIX_REFRESH = 1;
static const int CFG_REFRESH_RATE = 0;
static const int CFG_TIRE_FIX = 1;
static const int CFG_FOV_FIX = 1;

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

static void WriteJmp(uint8_t* at, void* to)
{
    uint8_t code[5];
    code[0] = 0xE9;
    *(int32_t*)(code + 1) = (int32_t)((uint8_t*)to - (at + 5));
    Patch(at, code, sizeof(code));
}

static BOOL HookIAT(const char* dll, const char* func, void* hook, void** orig)
{
    uint8_t* base = (uint8_t*)GetModuleHandleW(NULL);
    IMAGE_NT_HEADERS* nt = (IMAGE_NT_HEADERS*)(base + ((IMAGE_DOS_HEADER*)base)->e_lfanew);
    IMAGE_DATA_DIRECTORY dir = nt->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_IMPORT];
    IMAGE_IMPORT_DESCRIPTOR* imp;

    if (!dir.VirtualAddress) return FALSE;
    for (imp = (IMAGE_IMPORT_DESCRIPTOR*)(base + dir.VirtualAddress); imp->Name; imp++) {
        IMAGE_THUNK_DATA* names, * funcs;
        if (_stricmp((const char*)(base + imp->Name), dll) != 0) continue;
        names = (IMAGE_THUNK_DATA*)(base + (imp->OriginalFirstThunk ? imp->OriginalFirstThunk : imp->FirstThunk));
        funcs = (IMAGE_THUNK_DATA*)(base + imp->FirstThunk);
        for (; names->u1.AddressOfData; names++, funcs++) {
            IMAGE_IMPORT_BY_NAME* ibn;
            if (IMAGE_SNAP_BY_ORDINAL(names->u1.Ordinal)) continue;
            ibn = (IMAGE_IMPORT_BY_NAME*)(base + names->u1.AddressOfData);
            if (strcmp((const char*)ibn->Name, func) != 0) continue;
            *orig = (void*)funcs->u1.Function;
            Patch(&funcs->u1.Function, &hook, sizeof(hook));
            return TRUE;
        }
    }
    return FALSE;
}

static uint32_t MakeTail(const uint8_t* src, size_t len, const uint8_t* back)
{
    uint8_t* m = (uint8_t*)VirtualAlloc(NULL, len + 5, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE);
    if (!m) return 0;
    memcpy(m, src, len);
    m[len] = 0xE9;
    *(int32_t*)(m + len + 1) = (int32_t)(back - (m + len + 5));
    return (uint32_t)m;
}

static uint8_t* Need(const char* name, const char* pattern, int nth)
{
    uint8_t* p = FindPattern(pattern, nth);
    if (!p) Log("pattern NOT found: %s[%d]", name, nth);
    return p;
}

static void SetFloat(float* dst, float v)
{
    if (dst) Patch(dst, &v, sizeof(v));
}

static int   g_w, g_h;
static float g_wsOffset = 120.0f;
static int   g_updateHud;
static int   g_hudReady;

static float* p_hudScale, * p_feHudPos;
static float* p_centre[7];
static int    g_centreCount;
static struct { float* x; float orig; } g_mirror[4];
static float* p_minimapPivot, * p_minimapDisp;
static void** g_feInstance;

static float GetAspect(void)
{
    if (g_w <= 0 || g_h <= 0) return 16.0f / 9.0f;
    return (float)g_w / (float)g_h;
}

static float* p_cursorScale, * p_arrestBlur;
static int    g_projReady;
static float  g_fovFlt1 = 1.0f, g_fovFlt2 = 0.5f, g_fovFlt3 = 1.0f;

static void OnResChange(int w, int h)
{
    float scale, pos, aspect;
    int i;

    if (w <= 0 || h <= 0) return;
    g_w = w;
    g_h = h;
    aspect = (float)w / (float)h;

    if (g_projReady) {
        SetFloat(p_cursorScale, 480.0f * aspect);
        SetFloat(p_arrestBlur, (1.0f / 640.0f) * ((4.0f / 3.0f) / aspect));
    }
    if (!g_hudReady) return;

    scale = (1.0f / (float)w * ((float)h / 480.0f)) * 2.0f;
    pos = 640.0f / (640.0f * scale);
    SetFloat(p_hudScale, scale);
    SetFloat(p_feHudPos, pos);
    for (i = 0; i < g_centreCount; i++) SetFloat(p_centre[i], pos);
    for (i = 0; i < 4; i++) SetFloat(g_mirror[i].x, g_mirror[i].orig - 320.0f + pos);

    g_wsOffset = ((float)w / (float)h * 480.0f - 640.0f) * 0.5f;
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

static void* s_leftGroup, * s_rightGroup;
static int   s_haveLeft, s_haveRight;
static float s_leftX, s_leftY, s_rightX, s_rightY;

static void __fastcall QueuePackageMessage(void* inst, void* edx, int msg, const char* pkg, int a4)
{
    void* left, * right;

    g_origQPM(inst, edx, msg, pkg, a4);

    left = g_findObject(pkg, 0x1603009E);
    right = g_findObject(pkg, 0x5D0101F1);

    if (left && left != s_leftGroup) { s_leftGroup = left; s_haveLeft = 0; }
    if (right && right != s_rightGroup) { s_rightGroup = right; s_haveRight = 0; }

    if (left) {
        if (!s_haveLeft) { g_getCenter(left, &s_leftX, &s_leftY); s_haveLeft = 1; }
        g_setCenter(left, s_leftX - g_wsOffset, s_leftY);
    }
    if (right) {
        if (!s_haveRight) { g_getCenter(right, &s_rightX, &s_rightY); s_haveRight = 1; }
        g_setCenter(right, s_rightX + g_wsOffset, s_rightY);
    }
}

static void* m_owner;
static float m_localX, m_childX[5];
static const int m_childOff[5] = { 60, 64, 68, 72, 144 };

static void __fastcall MinimapAdjust(void* self, void* edx, char wide)
{
    uint8_t* s = (uint8_t*)self;
    float offset = wide ? -g_wsOffset : g_wsOffset;
    int i;
    uint8_t* child, * data;

    (void)edx;
    SetFloat(p_minimapPivot, wide ? -g_wsOffset : 0.0f);
    SetFloat(p_minimapDisp, wide ? -0.9375f : 0.9375f);

    if (m_owner != self) {
        m_localX = *(float*)(s + 184);
        for (i = 0; i < 5; i++) {
            child = (uint8_t*)*(uint32_t*)(s + m_childOff[i]);
            data = (uint8_t*)*(uint32_t*)(child + 44);
            m_childX[i] = *(float*)(data + 28);
        }
        m_owner = self;
    }

    *(float*)(s + 184) = m_localX + offset;
    for (i = 0; i < 5; i++) {
        child = (uint8_t*)*(uint32_t*)(s + m_childOff[i]);
        data = (uint8_t*)*(uint32_t*)(child + 44);
        *(float*)(data + 28) = m_childX[i] + offset;
    }
    child = (uint8_t*)*(uint32_t*)(s + 144);
    data = (uint8_t*)*(uint32_t*)(child + 44);
    *(uint32_t*)(data + 32) = *(uint32_t*)(s + 188);
}

static void(__fastcall* g_origSetWide)(void*, void*);

static void __fastcall SetWideScreenMode(void* self, void* edx)
{
    uint8_t* s = (uint8_t*)self;

    if (g_updateHud) {
        if (s[816]) {
            QueuePackageMessage(*g_feInstance, 0, 0x62ED04EC, *(const char**)(s + 36), 0);
            if (*(void**)(s + 800)) MinimapAdjust(*(void**)(s + 800), 0, 1);
        }
        else {
            QueuePackageMessage(*g_feInstance, 0, 0x53EC068C, *(const char**)(s + 36), 0);
            if (*(void**)(s + 800)) MinimapAdjust(*(void**)(s + 800), 0, 0);
        }
        g_updateHud = 0;
    }
    g_origSetWide(self, edx);
}

typedef struct { float x0, y0, x1, y1, z, u0, v0, u1, v1; } MovieQuad;

static void** g_pDevice;
static uint32_t g_movieOrig, g_movieRet;

static int IsPow2(int v)
{
    return v > 0 && (v & (v - 1)) == 0;
}

static void ClearBlack(void)
{
    typedef long(__stdcall* Clear_t)(void*, DWORD, const void*, DWORD, DWORD, float, DWORD);
    void* dev = g_pDevice ? *g_pDevice : NULL;
    if (dev) ((Clear_t)(*(void***)dev)[43])(dev, 0, NULL, 1, 0xFF000000u, 1.0f, 0);
}

static void __cdecl MovieHook(uint32_t renderObject, uint32_t espOrig)
{
    MovieQuad* q = (MovieQuad*)espOrig;
    uint32_t tex = *(uint32_t*)(espOrig + 0x48);
    const float* m = (const float*)(renderObject + 0x30);
    float ow, oh, aspect, contentAspect, crop = 0.0f, canvasW, boxW, boxH, width, height, halfX, halfY, v;
    int fw, fh, full;

    if (!tex) return;
    fw = *(int16_t*)(tex + 0x44);
    fh = *(int16_t*)(tex + 0x46);
    ow = fabsf(m[0]);
    oh = fabsf(m[5]);
    if (ow < 1.0f || oh < 1.0f || fw <= 0 || fh <= 0) return;

    aspect = GetAspect();
    full = ow >= 600.0f && oh >= 450.0f;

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

    if (full && !CFG_FMV_FILL) {
        if (boxW > boxH * 4.0f / 3.0f) boxW = boxH * 4.0f / 3.0f;
        if (boxH > boxW * 3.0f / 4.0f) boxH = boxW * 3.0f / 4.0f;
    }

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

    if (full) ClearBlack();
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
    static const int mirrorOff[4] = { 4, 23, 45, 67 };

    p = Need("hudScale", "D8 0D ? ? ? ? D8 25 ? ? ? ? D9 5C 24 20 D9 46 04", 0);
    if (!p) return;
    p_hudScale = *(float**)(p + 2);

    p = Need("feHudPos", "D8 25 ? ? ? ? D9 5C 24 14 DB 05 ? ? ? ? D8 25 ? ? ? ? D9 5C 24 1C 74 20", 0);
    if (!p) return;
    p_feHudPos = *(float**)(p + 2);

    for (i = 0; i < 6; i++) {
        p = Need("centre", "C7 84 24 ? ? 00 00 00 00 A0 43 C7 84 24 ? ? 00 00 00 00 70 43", i);
        if (!p) return;
        p_centre[g_centreCount++] = (float*)(p + 7);
    }
    p = Need("centre7", "C7 44 24 ? 00 00 A0 43 C7 44 24 ? 00 00 70 43", 0);
    if (!p) return;
    p_centre[g_centreCount++] = (float*)(p + 4);

    p = Need("mirror", "C7 44 24 ? 00 00 E1 43 C7 44 24 ? 00 00 98 41 C7 84 24", 0);
    if (!p) return;
    for (i = 0; i < 4; i++) {
        g_mirror[i].x = (float*)(p + mirrorOff[i]);
        g_mirror[i].orig = *g_mirror[i].x;
    }

    p = Need("minimapGlobals", "C7 05 ? ? ? ? ? ? ? ? C7 05 ? ? ? ? ? ? ? ? EB ? ? ? ? ? ? ? C7 05 ? ? ? ? ? ? ? ? C7 05 ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? 8B 41", 0);
    if (!p) return;
    p_minimapPivot = *(float**)(p + 2);
    p_minimapDisp = *(float**)(p + 12);

    p = Need("setCenter", "E8 ? ? ? ? 8B 56 ? 8B 46 ? 52 50 E8 ? ? ? ? 83 C4 ? 8B C6", 0);
    if (!p) return;
    g_setCenter = (SetCenter_t)BranchDest(p);
    p = Need("getCenter", "E8 ? ? ? ? ? ? ? ? ? ? ? ? 8B 97 ? ? ? ? 8D 44 24 ? 50 8D 4C 24 ? ? ? ? ? 51 52 E8", 0);
    if (!p) return;
    g_getCenter = (GetCenter_t)BranchDest(p);
    p = Need("findObject", "E8 ? ? ? ? 83 C4 ? 50 56 68 ? ? ? ? 8B CF E8 ? ? ? ? 5F 5E 5B C2", 0);
    if (!p) return;
    g_findObject = (FindObject_t)BranchDest(p);
    p = Need("feInstance", "8B 0D ? ? ? ? 83 C4 ? 50 E8 ? ? ? ? 8B 4C 24 ? 64 89 0D", 0);
    if (!p) return;
    g_feInstance = *(void***)(p + 2);

    p = Need("setWide", "E8 ? ? ? ? 0B FB 0F 84 ? ? ? ? 8B 8E ? ? ? ? 85 C9", 0);
    q = Need("minimapAdjust", "E8 ? ? ? ? 5E C3 8B 46 ? 50", 0);
    if (!p || !q) return;
    {
        uint8_t* setWide = BranchDest(p);
        uint8_t* adjust = BranchDest(q);
        static const uint8_t setWideHead[5] = { 0xA1, 0x90, 0xCF, 0x91, 0x00 };
        if (memcmp(setWide, setWideHead, 5) != 0) { Log("SetWideScreenMode prologue differs"); return; }
        g_origSetWide = (void(__fastcall*)(void*, void*))MakeTail(setWide, 5, setWide + 5);
        WriteJmp(setWide, (void*)SetWideScreenMode);
        WriteJmp(adjust, (void*)MinimapAdjust);
    }

    p = Need("queuePackageMessage", "E8 ? ? ? ? 8B 8E ? ? ? ? 85 C9 74 ? 6A ? E8 ? ? ? ? 5E C3", 0);
    q = Need("queuePackageMessage", "E8 ? ? ? ? 8B 8E ? ? ? ? 85 C9 74 ? 6A ? E8 ? ? ? ? 5E C3", 1);
    if (!p || !q) return;
    g_origQPM = (QPM_t)BranchDest(p);
    for (i = 0; i < 2; i++) {
        uint8_t* site = i ? q : p;
        int32_t rel = (int32_t)((uint8_t*)QueuePackageMessage - (site + 5));
        Patch(site + 1, &rel, 4);
    }

    {
        static const struct { const char* name; const char* pat; int off; uint8_t b[4]; } force[4] = {
            { "force1", "3A 55 34 0F 85 0B 02 00 00 A1", 0,{ 0x80, 0xFA, 0x01, 0x0F } },
            { "force2", "8A 41 34 38 86 30 03 00 00 74 52 84 C0", 0,{ 0xB0, 0x01, 0x90, 0x38 } },
            { "force3", "8A 40 34 5F 5E 5D 3B CB 5B 75 12", 0,{ 0xB0, 0x01, 0x90, 0x5F } },
            { "force4", "38 48 34 74 31 8B 4E 38 68 7E 78 8E 90", 0,{ 0x80, 0xF9, 0x01, 0x74 } }
        };
        for (i = 0; i < 4; i++) {
            p = Need(force[i].name, force[i].pat, 0);
            if (!p) return;
            Patch(p + force[i].off, force[i].b, 4);
        }
    }

    g_hudReady = 1;
    Log("widescreen HUD applied: scale=%p minimapAdjust=%p", (void*)p_hudScale, (void*)q);
}

static void ApplyMovieFit(void)
{
    uint8_t* dev = Need("device", "A1 ? ? ? ? ? ? 68 ? ? ? ? 50 FF 51 ? A1", 0);
    uint8_t* p = Need("movie", "68 00 00 80 3F 68 00 00 00 3F 68 00 00 00 3F 68 00 00 00 BF 68 00 00 00 BF 8B CB E8 ? ? ? ? 8B 4C 24 18 89 4B 14", 0);
    if (!dev || !p) return;
    g_pDevice = *(void***)(dev + 1);
    p += 27;
    g_movieOrig = (uint32_t)BranchDest(p);
    g_movieRet = (uint32_t)(p + 5);
    WriteJmp(p, (void*)MovieStub);
    Log("movie fit applied");
}

static float g_fovPush;
static uint32_t g_fovBack;

static float __cdecl FovSelect(uint32_t view)
{
    float hor = 1.0f / (GetAspect() / (4.0f / 3.0f));

    if (view == 1 || view == 4) {
        g_fovFlt1 = hor;
        g_fovFlt2 = 0.43434f;
        g_fovFlt3 = 1.215f;
    }
    else {
        g_fovFlt1 = 1.0f;
        g_fovFlt2 = 0.5f;
        g_fovFlt3 = 1.0f;
    }
    return view == 3 ? 0.4f : 1.0f;
}

static __declspec(naked) void FovStub(void)
{
    __asm {
        pushad
        push ecx
        call FovSelect
        add esp, 4
        fstp dword ptr[g_fovPush]
        popad
        mov eax, dword ptr[edi + 0x60]
        fld dword ptr[g_fovPush]
        cmp ecx, 1
        jmp dword ptr[g_fovBack]
    }
}

static void ApplyProjectionFix(void)
{
    uint8_t* site = Need("projectionSite", "83 F9 01 8B 47 60 DB 40 18 DA 70 14", 0);
    uint8_t* c1 = Need("projectionX", "D8 3D ? ? ? ? D9 5C 24 20 DB 44 24 30 D8 4C 24 2C", 0);
    uint8_t* c2 = Need("projectionHalf", "D8 0D ? ? ? ? E8 ? ? ? ? 8B F8 57 E8", 1);
    uint8_t* c3 = Need("projectionY", "D8 3D ? ? ? ? D9 44 24 20 D8 64 24 24", 0);
    uint8_t* cur = Need("cursorScale", "D8 0D ? ? ? ? DA 74 24 18 E8 ? ? ? ? 89 46 04 EB 03", 0);
    uint8_t* blur = Need("arrestBlur", "D8 0D ? ? ? ? 8B 4C 24 18 8B 54 24 1C", 0);
    static const uint8_t nops[7] = { 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90 };
    float* f1 = &g_fovFlt1, * f2 = &g_fovFlt2, * f3 = &g_fovFlt3;

    if (!site || !c1 || !c2 || !c3 || !cur || !blur) return;

    p_cursorScale = *(float**)(cur + 2);
    p_arrestBlur = *(float**)(blur + 2);
    Patch(c1 + 2, &f1, 4);
    Patch(c2 + 2, &f2, 4);
    Patch(c3 + 2, &f3, 4);

    g_fovBack = (uint32_t)(site + 12);
    WriteJmp(site, (void*)FovStub);
    Patch(site + 5, nops, sizeof(nops));

    g_projReady = 1;
    if (g_w > 0 && g_h > 0) OnResChange(g_w, g_h);
    Log("projection fix applied: site=%p cursorScale=%p", (void*)site, (void*)p_cursorScale);
}

static void ApplyVsyncOff(void)
{
    uint8_t* p = Need("vsync", "F7 DA 1B D2 81 E2 01 00 00 80 81 C2 00 00 00 80 89 15", 0);
    uint8_t zero = 0;
    if (!p) return;
    Patch(p + 6, &zero, 1);
    Log("present interval forced to immediate");
}

static const int ORIG_RES[6][2] = { { 640, 480 },{ 800, 600 },{ 1024, 768 },{ 1280, 960 },{ 1280, 1024 },{ 1600, 1200 } };
static int      g_resW[6], g_resH[6];
static uint32_t g_resHash[6];
static wchar_t  g_resText[6][16];

static uint32_t BinHash(const char* s)
{
    uint32_t h = 0xFFFFFFFFu;
    while (*s) h = h * 33 + (uint8_t)*s++;
    return h;
}

typedef struct { int w, h, sameAspect; } ModeInfo;

static int CmpModeDesc(const void* a, const void* b)
{
    const ModeInfo* x = (const ModeInfo*)a, * y = (const ModeInfo*)b;
    if (x->sameAspect != y->sameAspect) return y->sameAspect - x->sameAspect;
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
        for (j = 0; j < n; j++)
            if (all[j].w == (int)dm.dmPelsWidth && all[j].h == (int)dm.dmPelsHeight) break;
        if (j < n) continue;
        all[n].w = (int)dm.dmPelsWidth;
        all[n].h = (int)dm.dmPelsHeight;
        all[n].sameAspect = fabsf((float)all[n].w / (float)all[n].h - deskAspect) < 0.02f;
        if (all[n].w * all[n].h > deskW * deskH) continue;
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
        sprintf(name, "OPT_VO_PC_RES_%dX%d", g_resW[i], g_resH[i]);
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
static GetRes_t g_origGetRes1, g_origGetRes2;

static void __stdcall GetResHook1(int* w, int* h)
{
    g_origGetRes1(w, h);
    OnResChange(*w, *h);
}

static void __stdcall GetResHook2(int* w, int* h)
{
    g_origGetRes2(w, h);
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
    static const uint8_t getHead[5] = { 0xA1, 0x1C, 0x18, 0x90, 0x00 };
    uint8_t* getter[2], * hashes, * site, * wide;
    int i, k;

    BuildResolutionList();

    for (i = 0; i < 2; i++) {
        uint32_t* table;
        getter[i] = Need("getResolution", "A1 ? ? ? ? 83 F8 ? 0F 87 ? ? ? ? FF 24 85 ? ? ? ?", i);
        if (!getter[i]) return;
        table = *(uint32_t**)(getter[i] + 17);
        for (k = 0; k < 6; k++)
            PatchResolutionSlot((uint8_t*)table[k], ORIG_RES[k][0], ORIG_RES[k][1], g_resW[k], g_resH[k]);
    }

    hashes = Need("resolutionLabels", "B8 9E D5 CB DC EB ? B8 16 B4 6B 6D EB ? B8 74 07 47 A7 EB ? B8 32 1B F2 4E EB ? B8 5A 05 31 2D EB ? B8 12 7B 66 76", 0);
    site = Need("localizedWideString", "E8 ? ? ? ? 83 C4 ? 84 C0 8D 6C 24 ? 75 ? 8B 6E ? 8B 56", 0);
    if (!hashes || !site) return;
    for (k = 0; k < 6; k++) Patch(hashes + 1 + 7 * k, &g_resHash[k], 4);

    wide = BranchDest(site);
    if (wide[0] == 0x8B && wide[1] == 0x54 && wide[2] == 0x24 && wide[3] == 0x0C && wide[4] == 0xE8) {
        uint8_t* tail = (uint8_t*)VirtualAlloc(NULL, 16, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE);
        uint8_t* callee = BranchDest(wide + 4);
        if (tail) {
            memcpy(tail, wide, 4);
            tail[4] = 0xE8;
            *(int32_t*)(tail + 5) = (int32_t)(callee - (tail + 9));
            tail[9] = 0xE9;
            *(int32_t*)(tail + 10) = (int32_t)((wide + 9) - (tail + 14));
            g_origWideString = (char(__cdecl*)(wchar_t*, int, int))tail;
            WriteJmp(wide, (void*)WideStringHook);
        }
    }
    else {
        Log("GetLocalizedWideString prologue differs, labels not hooked");
    }

    for (i = 0; i < 2; i++) {
        if (memcmp(getter[i], getHead, 5) != 0) { Log("getter %d prologue differs", i); continue; }
        if (i == 0) {
            g_origGetRes1 = (GetRes_t)MakeTail(getter[i], 5, getter[i] + 5);
            WriteJmp(getter[i], (void*)GetResHook1);
        }
        else {
            g_origGetRes2 = (GetRes_t)MakeTail(getter[i], 5, getter[i] + 5);
            WriteJmp(getter[i], (void*)GetResHook2);
        }
    }
    Log("resolution list applied");
}

typedef struct { uint32_t oldHash, newHash; intptr_t texture; } ReplacementEntry;

static void* (__cdecl* g_getTextureInfo)(uint32_t, int, int);
static uint32_t g_tireTail;

static uint32_t HashContinue(const char* s, uint32_t h)
{
    while (*s) h = h * 33 + (uint8_t)*s++;
    return h;
}

static void __cdecl TireHook(uint32_t esi)
{
    uint32_t tireStyle = HashContinue("TIRE_STYLE01", 0xFFFFFFFFu);
    ReplacementEntry* table, * spare, * tire;
    uint32_t carTire;

    if (g_getTextureInfo(tireStyle, 0, 0)) return;

    table = (ReplacementEntry*)(esi + 0x23C);
    spare = &table[10];
    tire = &table[12];
    carTire = tire->oldHash;

    spare->oldHash = tireStyle;
    spare->newHash = tire->newHash ? tire->newHash : carTire;
    spare->texture = -1;
    if (!tire->newHash) {
        tire->oldHash = HashContinue("_N", tireStyle);
        tire->newHash = HashContinue("_N", carTire);
        tire->texture = -1;
    }
}

static __declspec(naked) void TireStub(void)
{
    __asm {
        pushad
        pushfd
        push esi
        call TireHook
        add esp, 4
        popfd
        popad
        jmp dword ptr[g_tireTail]
    }
}

static void ApplyTireFix(void)
{
    uint8_t* get = Need("getTextureInfo", "53 55 56 57 8B 7C 24 14 85 FF 0F 84 ? ? ? ? 8B C7 25 FF 00 00 00 8B 04 85", 0);
    uint8_t* p = Need("carRenderInfo", "68 ? ? ? ? E8 ? ? ? ? 68 ? ? ? ? 89 86 D8 02 00 00", 0);
    if (!get || !p) return;
    g_getTextureInfo = (void* (__cdecl*)(uint32_t, int, int))get;
    g_tireTail = MakeTail(p, 5, p + 5);
    WriteJmp(p, (void*)TireStub);
    Log("tire fix applied");
}

static float     g_stepTime = 1.0f / 60.0f;
static LONGLONG  g_qpcFreq, g_nextFrame;
static HANDLE    g_timer;
static uint32_t  g_getTime, g_runSteps, g_ftolOrig;
static float* g_realFrameTime;
static float* g_pSimTime;
static uint32_t  g_leaderTail, g_simTimeTail;

static LONGLONG QpcNow(void)
{
    LARGE_INTEGER n;
    QueryPerformanceCounter(&n);
    return n.QuadPart;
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

static void WaitForFrame(void)
{
    LONGLONG period = (LONGLONG)((double)g_qpcFreq * g_stepTime + 0.5);
    LONGLONG now = QpcNow();

    if (g_nextFrame == 0 || now - g_nextFrame > period) g_nextFrame = now;
    else if (now < g_nextFrame) WaitUntil(g_nextFrame);
    g_nextFrame += period;
}

static int g_refreshHz = 60;

static int ComputeLimit(void)
{
    int limit;

    if (CFG_FPS_LIMIT > 0) limit = CFG_FPS_LIMIT;
    else limit = CFG_FPS_LIMIT == -2 ? g_refreshHz * 2 : g_refreshHz;

    if (limit < 30) limit = 30;
    if (limit > 1000) limit = 1000;
    return limit;
}

static double __fastcall SimService(uintptr_t sim, void* edx, uint8_t forceSteps)
{
    int32_t* lastTicks = (int32_t*)(sim + 0x14);
    float* totalTime = (float*)(sim + 0x18);
    float* fraction = (float*)(sim + 0x1C);
    float step;
    int32_t ticks = 0;
    float elapsed, due;
    uint32_t steps;

    (void)edx;
    {
        float newStep = 1.0f / (float)ComputeLimit();
        if (newStep != g_stepTime) {
            g_stepTime = newStep;
            *(float*)(sim + 0x20) = newStep;
            Log("simulation rate set to %d steps per second", ComputeLimit());
        }
    }
    step = *(float*)(sim + 0x20);
    ((void(__fastcall*)(uintptr_t, void*, int32_t*))g_getTime)(sim, NULL, &ticks);
    elapsed = (float)(ticks - *lastTicks) * 0.00025f;
    *lastTicks = ticks;
    if (elapsed < 0.0f) return 0.0;

    if (!forceSteps) WaitForFrame();

    *totalTime += elapsed;
    due = elapsed / step + *fraction;
    steps = due > 0.5f ? (uint32_t)(due + 0.5f) : 0;
    *fraction = due - (float)steps;
    if (forceSteps) {
        steps = 4;
        *fraction = 0.0f;
    }

    ((void(__fastcall*)(uintptr_t, void*, uint32_t))g_runSteps)(sim, NULL, steps);
    return (double)steps * step;
}

static uint32_t TakeTicks(double* carry, double perSecond)
{
    double ticks = (double)*g_realFrameTime * perSecond + *carry;
    double whole;

    if (ticks < 0.0) ticks = 0.0;
    whole = floor(ticks);
    *carry = ticks - whole;
    return (uint32_t)whole;
}

static uint32_t __cdecl FrontEndTicks(void)
{
    static double carry;
    return TakeTicks(&carry, 1200.0);
}

static uint32_t __cdecl MemcardTicks(void)
{
    static double carry;
    return TakeTicks(&carry, 1000.0);
}

static __declspec(naked) void FrontEndTicksStub(void)
{
    __asm {
        call dword ptr[g_ftolOrig]
        push ecx
        push edx
        call FrontEndTicks
        pop edx
        pop ecx
        ret
    }
}

static __declspec(naked) void MemcardTicksStub(void)
{
    __asm {
        call dword ptr[g_ftolOrig]
        push ecx
        push edx
        call MemcardTicks
        pop edx
        pop ecx
        ret
    }
}

static void __cdecl LeaderboardHook(uint32_t ebp)
{
    static double carry;
    int ticks = (int)TakeTicks(&carry, 60.0);
    int32_t* counter = (int32_t*)(ebp + 0x228);

    if (*counter > 0) {
        int v = *counter - ticks + 1;
        *counter = v < 1 ? 1 : v;
    }
}

static __declspec(naked) void LeaderboardStub(void)
{
    __asm {
        pushad
        push ebp
        call LeaderboardHook
        add esp, 4
        popad
        jmp dword ptr[g_leaderTail]
    }
}

static void __cdecl OnSimStep(float step)
{
    static double exact;
    static float written;

    if (*g_pSimTime != written + step) {
        exact = *g_pSimTime;
    }
    else {
        exact += step;
        *g_pSimTime = (float)exact;
    }
    written = *g_pSimTime;
}

static __declspec(naked) void SimTimeStub(void)
{
    __asm {
        pushad
        push dword ptr[esi + 0x1C]
        call OnSimStep
        add esp, 4
        popad
        jmp dword ptr[g_simTimeTail]
    }
}

static int DesktopRefresh(void)
{
    DEVMODEA dm;
    HDC dc;
    int hz = 0;

    memset(&dm, 0, sizeof(dm));
    dm.dmSize = sizeof(dm);
    if (EnumDisplaySettingsA(NULL, ENUM_CURRENT_SETTINGS, &dm) && dm.dmDisplayFrequency > 1) return (int)dm.dmDisplayFrequency;

    dc = GetDC(NULL);
    if (dc) {
        hz = GetDeviceCaps(dc, VREFRESH);
        ReleaseDC(NULL, dc);
    }
    return hz > 1 ? hz : 0;
}

static void ApplyFrameRate(void)
{
    uint8_t* step = Need("simStep", "E8 ? ? ? ? 68 89 88 88 3C", 0);
    uint8_t* service = Need("simService", "51 56 57 8D 44 24 08 50 8B F1 E8 ? ? ? ? 8B 7C 24 08 8B 46 14 8B CF", 0);
    uint8_t* real = Need("realTime", "DD D8 75 05 B8 01 00 00 00 D9 05", 0);
    uint8_t* front = Need("frontEndTicks", "D9 05 ? ? ? ? 50 D8 0D ? ? ? ? E8 ? ? ? ? 8B 15 ? ? ? ? 8B 0A 50 E8", 0);
    uint8_t* memcard = Need("memcardTicks", "D9 05 ? ? ? ? D8 0D ? ? ? ? E8 ? ? ? ? 50 8B CE E8", 0);
    uint8_t* leader = Need("leaderboard", "8B 95 28 02 00 00 4A 8B C2 85 C0 53 57 89 95 28 02 00 00", 0);
    uint8_t* simTime = Need("simTime", "D9 05 ? ? ? ? 8B 0D ? ? ? ? D8 46 1C 8B D8 A1 ? ? ? ? 41 D9 1D ? ? ? ? 3B C7 89 0D", 0);
    LARGE_INTEGER freq;
    int limit, i;
    uint8_t jmpShort = 0xEB;
    int32_t rel;

    if (!step || !service || !real || !front || !memcard || !leader || !simTime) return;

    if (DesktopRefresh() > 0) g_refreshHz = DesktopRefresh();
    limit = ComputeLimit();
    g_stepTime = 1.0f / (float)limit;
    Log("desktop refresh: %d Hz", g_refreshHz);

    QueryPerformanceFrequency(&freq);
    g_qpcFreq = freq.QuadPart;
    g_timer = CreateWaitableTimerExW(NULL, NULL, 0x00000002, TIMER_ALL_ACCESS);

    Patch(step + 6, &g_stepTime, 4);

    g_getTime = (uint32_t)BranchDest(service + 10);
    g_runSteps = 0;
    for (i = 0; i < 0x100 - 4; i++) {
        if (service[i] == 0x57 && service[i + 1] == 0x8B && service[i + 2] == 0xCE && service[i + 3] == 0xE8) {
            g_runSteps = (uint32_t)BranchDest(service + i + 3);
            break;
        }
    }
    if (!g_runSteps) { Log("frame rate: RunSteps not found"); return; }
    WriteJmp(service, (void*)SimService);

    Patch(real + 2, &jmpShort, 1);

    g_realFrameTime = *(float**)(front + 2);
    g_ftolOrig = (uint32_t)BranchDest(front + 13);
    rel = (int32_t)((uint8_t*)FrontEndTicksStub - (front + 13 + 5));
    Patch(front + 14, &rel, 4);
    rel = (int32_t)((uint8_t*)MemcardTicksStub - (memcard + 12 + 5));
    Patch(memcard + 13, &rel, 4);

    g_leaderTail = MakeTail(leader, 6, leader + 6);
    WriteJmp(leader, (void*)LeaderboardStub);
    { uint8_t nop = 0x90; Patch(leader + 5, &nop, 1); }

    g_pSimTime = *(float**)(simTime + 2);
    g_simTimeTail = MakeTail(simTime + 0x1D, 8, simTime + 0x1D + 8);
    WriteJmp(simTime + 0x1D, (void*)SimTimeStub);
    {
        static const uint8_t nops[3] = { 0x90, 0x90, 0x90 };
        Patch(simTime + 0x1D + 5, nops, 3);
    }

    Log("frame rate applied: %d steps per second", limit);
}

static uint32_t* g_presentParams;
static void(__cdecl* g_origBuildPresent)(int, int);

static int PickRefresh(int w, int h)
{
    DEVMODEA dm;
    int i, best = 0, wanted = 0;

    for (i = 0; ; i++) {
        memset(&dm, 0, sizeof(dm));
        dm.dmSize = sizeof(dm);
        if (!EnumDisplaySettingsA(NULL, i, &dm)) break;
        if ((int)dm.dmPelsWidth != w || (int)dm.dmPelsHeight != h || dm.dmBitsPerPel < 32) continue;
        if ((int)dm.dmDisplayFrequency > best) best = (int)dm.dmDisplayFrequency;
        if (CFG_REFRESH_RATE > 0 && (int)dm.dmDisplayFrequency == CFG_REFRESH_RATE) wanted = CFG_REFRESH_RATE;
    }
    return wanted ? wanted : best;
}

static void __cdecl BuildPresentHook(int w, int h)
{
    g_origBuildPresent(w, h);
    if (g_presentParams[8] == 0) {
        int hz = PickRefresh(w, h);
        if (hz > 1) {
            g_presentParams[12] = (uint32_t)hz;
            g_refreshHz = hz;
        }
        Log("present parameters: %dx%d fullscreen, refresh set to %d Hz", w, h, hz);
    }
    else if (DesktopRefresh() > 0) {
        g_refreshHz = DesktopRefresh();
        Log("present parameters: %dx%d windowed, desktop refresh %d Hz", w, h, g_refreshHz);
    }
}

static void ApplyRefreshFix(void)
{
    uint8_t* p = Need("buildPresentParameters", "57 33 C0 B9 0E 00 00 00 BF 2C E8 93 00 F3 AB A1 F0 2B 98 00", 0);
    if (!p) return;
    g_presentParams = *(uint32_t**)(p + 9);
    g_origBuildPresent = (void(__cdecl*)(int, int))MakeTail(p, 8, p + 8);
    WriteJmp(p, (void*)BuildPresentHook);
    Log("refresh fix applied");
}

static void Init(void)
{
    Log("init, base=%p", (void*)GetModuleHandleW(NULL));
    if (CFG_WIDESCREEN_HUD) { ApplyWidescreenHud(); ApplyMovieFit(); }
    if (CFG_ALL_RESOLUTIONS) ApplyResolutions();
    if (CFG_FORCE_VSYNC_OFF) ApplyVsyncOff();
    if (CFG_FRAME_RATE)      ApplyFrameRate();
    if (CFG_FIX_REFRESH)     ApplyRefreshFix();
    if (CFG_FOV_FIX)         ApplyProjectionFix();
    if (CFG_TIRE_FIX)        ApplyTireFix();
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