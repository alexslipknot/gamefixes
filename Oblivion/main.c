#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <objbase.h>
#include <stdio.h>
#include <stdarg.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>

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
    uint8_t code[16];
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


static LONGLONG g_qpcFreq, g_lastQpc;
static float* g_timeScale, * g_fMaxTimeSetting, * g_hkMaxTime;

static void(__fastcall* g_origUpdate)(void*, void*, uint32_t);
static void(__cdecl* g_origStep)(float, uint32_t);

static LONGLONG QpcNow(void)
{
    LARGE_INTEGER n;
    QueryPerformanceCounter(&n);
    return n.QuadPart;
}

static DWORD WINAPI TickCountHook(void)
{
    return (DWORD)(QpcNow() * 1000 / g_qpcFreq);
}

static void __fastcall UpdateHook(uint8_t* timer, void* edx, uint32_t tick)
{
    LONGLONG now = QpcNow();

    g_origUpdate(timer, edx, tick);
    if (!timer[0] && *(float*)(timer + 4) == 0.0f && g_lastQpc) {
        double dt = (double)(now - g_lastQpc) / (double)g_qpcFreq;
        if (dt > 1.0 / 6.0) dt = 1.0 / 6.0;
        *(float*)(timer + 0x0C) = (float)(dt * *g_timeScale);
    }
    g_lastQpc = now;
}

static void __cdecl StepHook(float dt, uint32_t flag)
{
    float base = *g_fMaxTimeSetting;
    if (base > 1.0f) base = 1.0f;
    *g_hkMaxTime = dt > 0.0f && dt < base ? dt : base;
    g_origStep(dt, flag);
}

static uint32_t g_refreshOut, g_refreshBack;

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

static uint32_t __cdecl RefreshHook(uint32_t* info, uint32_t requested)
{
    uint32_t hz = (uint32_t)PickRefresh((int)info[0], (int)info[1]);
    Log("fullscreen refresh: requested %u, using %u Hz for %ux%u", requested, hz > requested ? hz : requested, info[0], info[1]);
    return hz > requested ? hz : requested;
}

static __declspec(naked) void RefreshStub(void)
{
    __asm {
        pushfd
        pushad
        mov eax, dword ptr[esp + 0x48 + 0x24]
        push eax
        push esi
        call RefreshHook
        add esp, 8
        mov dword ptr[g_refreshOut], eax
        popad
        popfd
        mov eax, dword ptr[g_refreshOut]
        sete cl
        jmp dword ptr[g_refreshBack]
    }
}

static void Init(void)
{
    uint8_t* update, * scale, * max, * step, * refresh;
    LARGE_INTEGER freq;
    void* orig;

    NEED(update, "FF 15 ? ? ? ? 50 B9 ? ? ? ? E8 ? ? ? ? D9 05 ? ? ? ? 0F B6 0D ? ? ? ? 51 51 D9 1C 24 E8", 0);
    NEED(scale, "D9 41 0C D8 0D ? ? ? ? D9 59 0C 83 C4 08 C2 04 00", 0);
    NEED(max, "D9 E8 D9 05 ? ? ? ? D8 D1 DF E0 F6 C4 05 7A 04 DD D9 EB 02 DD D8 56 D9 1D ? ? ? ?", 0);

    NEED(refresh, "8B 44 24 48 0F 94 C1 8D 7E 30 89 07 8B 44 24 4C 50 89 56 1C", 0);

    QueryPerformanceFrequency(&freq);
    g_qpcFreq = freq.QuadPart;
    g_timeScale = *(float**)(scale + 5);
    g_fMaxTimeSetting = *(float**)(max + 4);
    g_hkMaxTime = *(float**)(max + 26);

    step = update + 35;
    g_origUpdate = (void(__fastcall*)(void*, void*, uint32_t))HookCall(update + 12, (void*)UpdateHook);
    g_origStep = (void(__cdecl*)(float, uint32_t))HookCall(step, (void*)StepHook);

    g_refreshBack = (uint32_t)(refresh + 7);
    WriteJmp(refresh, (void*)RefreshStub, 7);

    if (!HookIAT("kernel32.dll", "GetTickCount", (void*)TickCountHook, &orig)) Log("GetTickCount import not found");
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