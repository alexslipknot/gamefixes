#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <objbase.h>
#include <stdio.h>
#include <stdarg.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <wchar.h>

#ifndef _M_IX86
#error "Build this as 32-bit (x86)."
#endif

static const int   CFG_POST_RACE_FIX = 1;
static const int   CFG_UNLOCK_FPS = 1;
static const float CFG_FPS_LIMIT = 0.0f;
static const int   CFG_ALL_RESOLUTIONS = 1;
static const int   CFG_SPECIAL_VINYLS = 1;
static const int   CFG_WIDESCREEN = 1;
static const int   CFG_XBOX_FOV = 1;
static const int   CFG_FMV_FULLSCREEN = 1;
static const int   CFG_HUD_WIDESCREEN = 1;
static const int   CFG_CROWD_FIX = 1;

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

static uint8_t  g_postRaceAccessed;
static uint32_t g_postRaceBack;
static uint32_t g_loc5C479A;
static uint32_t g_loc5C47B0;

static __declspec(naked) void PostRaceEnter(void)
{
    __asm {
        mov byte ptr[g_postRaceAccessed], 1
        mov byte ptr[esp + 0x30], 4
        jmp dword ptr[g_postRaceBack]
    }
}

static __declspec(naked) void PostRacePropagate(void)
{
    __asm {
        cmp byte ptr[g_postRaceAccessed], 0
        je not_accessed
        jmp dword ptr[g_loc5C479A]
        not_accessed:
        jmp dword ptr[g_loc5C47B0]
    }
}

static __declspec(naked) void PostRaceExit(void)
{
    __asm {
        mov byte ptr[g_postRaceAccessed], 0
        pop esi
        retn 4
    }
}

static void ApplyPostRaceFix(void)
{
    uint8_t* enter = FindPattern("C6 44 24 30 04 E8 ? ? ? ? 6A 0A", 0);
    uint8_t* exit_ = FindPattern("C7 46 ? ? ? ? ? E8 ? ? ? ? C6 86 ? ? ? ? ? 5E C2 04 00", 0);
    uint8_t* prop = FindPattern("80 BE C6 00 00 00 00 E9 ? ? ? ? EB 0A", 0);
    uint8_t* l479A = NULL;
    uint8_t* l47B0 = FindPattern("8B 46 04 8B 4C 24 08 8B 16 89 46 14 8B 82 ? ? ? ? 89 4E 04 8B CE FF D0 8B 8E", 0);
    int i;

    for (i = 0; exit_ && i < 16; i++) {
        uint8_t* c = FindPattern("75 0B C6 86 C8 00 00 00 01 5E C2 04 00", i);
        if (!c) break;
        if (c < exit_ && (size_t)(exit_ - c) < 0x100) { l479A = c; break; }
    }

    Log("post-race: enter=%p exit=%p propagate=%p loc479A=%p loc47B0=%p",
        (void*)enter, (void*)exit_, (void*)prop, (void*)l479A, (void*)l47B0);
    if (!enter || !exit_ || !prop || !l479A || !l47B0) {
        Log("post-race fix skipped: pattern missing");
        return;
    }

    g_postRaceBack = (uint32_t)(enter + 5);
    g_loc5C479A = (uint32_t)l479A;
    g_loc5C47B0 = (uint32_t)l47B0;

    WriteJmp(enter, (void*)PostRaceEnter);
    WriteJmp(exit_ + 19, (void*)PostRaceExit);
    WriteJmp(prop + 7, (void*)PostRacePropagate);
    Log("post-race fix applied");
}

static void ApplyFpsUnlock(void)
{
    uint8_t* p = FindPattern("D9 44 24 08 D9 05 ? ? ? ? DF F1 DD D8 76 1A", 0);
    float* limitMs;
    float newMs;

    if (!p) { Log("FPS limiter pattern NOT found"); return; }
    limitMs = *(float**)(p + 6);
    newMs = (CFG_FPS_LIMIT > 0.0f) ? (1000.0f / CFG_FPS_LIMIT) : 0.0f;
    Log("FPS limiter: constant=%p %f ms -> %f ms", (void*)limitMs, *limitMs, newMs);
    Patch(limitMs, &newMs, sizeof(newMs));
}

static uint32_t g_resFound, g_resFail;

static int __cdecl AcceptMode(int width, int height)
{
    return width >= 640 && height >= 480;
}

static __declspec(naked) void ResolutionStub(void)
{
    __asm {
        push ecx
        push edx
        call AcceptMode
        add esp, 8
        test eax, eax
        jnz accepted
        jmp dword ptr[g_resFail]
        accepted:
        jmp dword ptr[g_resFound]
    }
}

static void ApplyAllResolutions(void)
{
    uint8_t* p = FindPattern("33 C0 39 88 ? ? ? ? 75 08 39 90 ? ? ? ? 74 0D 83 C0 08 83 F8 58 72 E8 E9 ? ? ? ? 8B 53 3C", 0);
    Log("resolution whitelist check=%p", (void*)p);
    if (!p) { Log("resolution fix skipped: pattern missing"); return; }

    g_resFound = (uint32_t)(p + 2 + 0x1D);
    g_resFail = (uint32_t)(p + 2 + 0x18 + 5) + *(int32_t*)(p + 2 + 0x19);
    WriteJmp(p, (void*)ResolutionStub);
    Log("resolution fix applied: accept=%p reject=%p", (void*)g_resFound, (void*)g_resFail);
}

static int* g_resX, * g_resY;
static float  g_ar = 1.0f;
static float  g_fmvH1 = 0.75f, g_fmvH2 = -0.75f, g_fmvL = -1.0f, g_fmvR = 1.0f;
static float  g_crowd = 0.6f;
static double g_hudBase = 4.0 / 3.0;
static double g_xboxHor = 1.26, g_xboxVer = 1.50;
static int    g_hudWidescreen = 1;
static uint32_t g_tailAspect, g_tailFov, g_tailFmv;
static uint32_t g_backHud, g_backCrowd, g_backHudws;

static void __cdecl ComputeAspect(void)
{
    float w1 = CFG_FMV_FULLSCREEN ? -1.0f : -0.75f;
    if (g_resX && g_resY && *g_resX > 0 && *g_resY > 0)
        g_ar = ((float)*g_resX / (float)*g_resY) * 0.5625f;
    g_fmvL = w1 / g_ar;
    g_fmvR = -w1 / g_ar;
    g_crowd = 0.6f / g_ar;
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

static __declspec(naked) void ComputeAspectSafe(void)
{
    __asm {
        pushfd
        pushad
        sub esp, 128
        movups[esp + 0], xmm0
        movups[esp + 16], xmm1
        movups[esp + 32], xmm2
        movups[esp + 48], xmm3
        movups[esp + 64], xmm4
        movups[esp + 80], xmm5
        movups[esp + 96], xmm6
        movups[esp + 112], xmm7
        call ComputeAspect
        movups xmm0, [esp + 0]
        movups xmm1, [esp + 16]
        movups xmm2, [esp + 32]
        movups xmm3, [esp + 48]
        movups xmm4, [esp + 64]
        movups xmm5, [esp + 80]
        movups xmm6, [esp + 96]
        movups xmm7, [esp + 112]
        add esp, 128
        popad
        popfd
        ret
    }
}

static __declspec(naked) void AspectStub(void)
{
    __asm {
        call ComputeAspectSafe
        jmp dword ptr[g_tailAspect]
    }
}

static __declspec(naked) void FmvStub(void)
{
    __asm {
        call ComputeAspectSafe
        jmp dword ptr[g_tailFmv]
    }
}

static __declspec(naked) void FovStub(void)
{
    __asm {
        pushfd
        cmp dword ptr[ebp + 8], 1
        jne skip
        movss xmm0, dword ptr[esp + 0x4C]
        divss xmm0, dword ptr[g_ar]
        movss dword ptr[esp + 0x4C], xmm0
        skip :
        popfd
            jmp dword ptr[g_tailFov]
    }
}

static __declspec(naked) void HudWidthStub(void)
{
    __asm {
        fdivr qword ptr[g_hudBase]
        fdiv dword ptr[g_ar]
        jmp dword ptr[g_backHud]
    }
}

static __declspec(naked) void CrowdStub(void)
{
    __asm {
        movss xmm0, dword ptr[g_crowd]
        jmp dword ptr[g_backCrowd]
    }
}

static __declspec(naked) void HudWidescreenStub(void)
{
    __asm {
        mov eax, dword ptr[g_hudWidescreen]
        mov dword ptr[ecx], eax
        jmp dword ptr[g_backHudws]
    }
}

static void ApplyWidescreen(void)
{
    uint8_t* res = FindPattern("A3 ? ? ? ? 89 35 ? ? ? ? C6 05", 0);
    uint8_t* aspect = FindPattern("F3 0F 10 05 ? ? ? ? F3 0F 11 04 24 D9 04 24 83 C4 0C", 0);
    uint8_t* force1 = FindPattern("A1 ? ? ? ? 83 EC 0C 80 B8 ? ? ? ? 00 74 ? B9 ? ? ? ? E8", 0);
    uint8_t* force2 = FindPattern("D9 C9 DF F1 DD D8 76 ? 0F B7 C3", 0);
    uint8_t* force3 = FindPattern("74 ? 8B 16 8B 42 ? FF D0 5E 5B", 0);
    uint8_t* fov = FindPattern("0F 57 C0 F3 0F 10 ? ? ? ? ? F3 0F 10 ? ? ? F3 0F 10 ? ? ? ? ? 8D 7E", 0);
    uint8_t* scale = FindPattern("DC 0D ? ? ? ? D9 5C 24 ? D9 44 24 ? DC 0D ? ? ? ? ? ? D9 44 24 ? DC 0D", 0);
    uint8_t* hud = FindPattern("DC 3D ? ? ? ? D9 5C 24 0C F3 0F 10", 0);
    uint8_t* fmv1 = FindPattern("80 BC 24 B0 00 00 00 00 DE F9 D9", 0);
    uint8_t* fmv2 = FindPattern("F3 0F 10 ? ? ? ? ? F3 0F 10 ? ? ? ? ? 0F 57 C0 F3 0F 10", 0);
    uint8_t* crowd = FindPattern("F3 0F 10 05 ? ? ? ? F3 0F 11 44 24 7C ? ? ? ? ? ? 2B C3 83 E8 01", 0);
    uint8_t* hudws = FindPattern("8B 4C 24 04 0F B6 C0 89 01 B0 01 C2 04 00", 0);
    uint8_t b;
    float h1;

    Log("widescreen: res=%p aspect=%p force=%p/%p/%p fov=%p scale=%p hud=%p fmv=%p/%p crowd=%p hudws=%p",
        (void*)res, (void*)aspect, (void*)force1, (void*)force2, (void*)force3, (void*)fov,
        (void*)scale, (void*)hud, (void*)fmv1, (void*)fmv2, (void*)crowd, (void*)hudws);
    if (!res || !aspect || !force1 || !force2 || !force3 || !fov || !scale || !hud ||
        !fmv1 || !fmv2 || !crowd || !hudws) {
        Log("widescreen fix skipped: pattern missing");
        return;
    }

    g_resX = *(int**)(res + 1);
    g_resY = *(int**)(res + 7);
    g_hudWidescreen = CFG_HUD_WIDESCREEN;
    h1 = CFG_FMV_FULLSCREEN ? 1.0f : 0.75f;
    g_fmvH1 = h1;
    g_fmvH2 = -h1;
    ComputeAspect();

    g_tailAspect = MakeTail(aspect + 8, 8, aspect + 16);
    g_tailFov = MakeTail(fov, 11, fov + 11);
    g_tailFmv = MakeTail(fmv1, 8, fmv1 + 8);
    g_backHud = (uint32_t)(hud + 6);
    g_backCrowd = (uint32_t)(crowd + 8);
    g_backHudws = (uint32_t)(hudws + 4 + 5);
    if (!g_tailAspect || !g_tailFov || !g_tailFmv) { Log("widescreen fix skipped: no memory"); return; }

    b = 0xEB;
    Patch(force1 + 15, &b, 1);
    Patch(force3, &b, 1);
    b = 0x90;
    Patch(force2 + 6, &b, 1);
    Patch(force2 + 7, &b, 1);

    WriteJmp(aspect + 8, (void*)AspectStub);
    WriteJmp(fov, (void*)FovStub);
    WriteJmp(hud, (void*)HudWidthStub);
    WriteJmp(fmv1, (void*)FmvStub);
    WriteJmp(hudws + 4, (void*)HudWidescreenStub);
    if (CFG_CROWD_FIX) WriteJmp(crowd, (void*)CrowdStub);

    if (CFG_XBOX_FOV) {
        double* hor = &g_xboxHor;
        double* ver = &g_xboxVer;
        Patch(scale + 2, &hor, sizeof(hor));
        Patch(scale + 16, &ver, sizeof(ver));
    }

    {
        float* p1 = &g_fmvH1, * p2 = &g_fmvL, * p3 = &g_fmvR, * p4 = &g_fmvH2;
        Patch(fmv2 + 4, &p1, sizeof(p1));
        Patch(fmv2 + 12, &p2, sizeof(p2));
        Patch(fmv2 + 23, &p3, sizeof(p3));
        Patch(fmv2 + 65, &p4, sizeof(p4));
    }
    Log("widescreen fix applied, ResX=%p ResY=%p", (void*)g_resX, (void*)g_resY);
}

static void ApplySpecialVinyls(void)
{
    uint8_t* p = FindPattern("3B 7C 24 38 0F 85 ? ? ? ? 83 FD FF 74 0E 85 ED 74 0A 3B 6C 24 3C 0F 85 ? ? ? ? 8B 4C 24 44 83 F9 FF 74 08 3B C1 0F 85 ? ? ? ? 83 F8 13 0F 84", 0);
    static const uint8_t nops[6] = { 0x90, 0x90, 0x90, 0x90, 0x90, 0x90 };
    uint8_t limit = 0x1B;

    if (!p) { Log("special vinyls pattern NOT found"); return; }
    Patch(p + 0x04, nops, sizeof(nops));
    Patch(p + 0x17, nops, sizeof(nops));
    Patch(p + 0x28, nops, sizeof(nops));
    Patch(p + 0x30, &limit, 1);
    Log("special vinyls applied: %p", (void*)p);
}

static void Init(void)
{
    Log("init, base=%p", (void*)GetModuleHandleW(NULL));
    if (CFG_POST_RACE_FIX)   ApplyPostRaceFix();
    if (CFG_UNLOCK_FPS)      ApplyFpsUnlock();
    if (CFG_ALL_RESOLUTIONS) ApplyAllResolutions();
    if (CFG_SPECIAL_VINYLS)  ApplySpecialVinyls();
    if (CFG_WIDESCREEN)      ApplyWidescreen();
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