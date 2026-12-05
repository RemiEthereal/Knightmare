#include <windows.h>
#include <tlhelp32.h>
#include <iostream>
#include <string>

// This version is "Setting-Agnostic" and fixes the WCHAR/C2664 errors
DWORD GetProcId(const char* procName) {
    DWORD procId = 0;
    HANDLE hSnap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);

    if (hSnap != INVALID_HANDLE_VALUE) {
        PROCESSENTRY32 pe;
        pe.dwSize = sizeof(PROCESSENTRY32);

        if (Process32First(hSnap, &pe)) {
            do {
                std::wstring wideName = pe.szExeFile;
                std::string currentProcessName(wideName.begin(), wideName.end());

                if (_stricmp(currentProcessName.c_str(), procName) == 0) {
                    procId = pe.th32ProcessID;
                    break;
                }
            } while (Process32Next(hSnap, &pe));
        }
    }
    CloseHandle(hSnap);
    return procId;
}

int main() {
    const char* dllName = "Knightmare.dll";
    const char* procName = "Tibia.exe";
    char exePath[MAX_PATH];

    // 1. BULLETPROOF PATH RESOLUTION
    // Get the exact folder where this Injector.exe is currently running
    GetModuleFileNameA(NULL, exePath, MAX_PATH);
    std::string pathStr = exePath;
    size_t lastSlash = pathStr.find_last_of("\\/");
    std::string dllPath = pathStr.substr(0, lastSlash + 1) + dllName;

    // 2. Wait for game
    std::cout << "[Loader] Searching for " << procName << "..." << std::endl;
    DWORD pid = 0;
    while (!(pid = GetProcId(procName))) {
        Sleep(1000);
    }

    std::cout << "[Loader] Found Tibia! (PID: " << pid << ")" << std::endl;
    std::cout << "[Loader] Attempting to inject: " << dllPath << std::endl;

    // 3. Open Process and Inject
    HANDLE hProc = OpenProcess(PROCESS_ALL_ACCESS, FALSE, pid);
    if (hProc && hProc != INVALID_HANDLE_VALUE) {

        // Allocate memory for the path string inside Tibia
        void* loc = VirtualAllocEx(hProc, nullptr, dllPath.length() + 1, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);

        if (loc) {
            // Write the path into Tibia's memory
            WriteProcessMemory(hProc, loc, dllPath.c_str(), dllPath.length() + 1, nullptr);

            // Safely get the address of LoadLibraryA
            LPVOID loadLibAddr = (LPVOID)GetProcAddress(GetModuleHandleA("kernel32.dll"), "LoadLibraryA");

            // Tell Tibia to run LoadLibraryA pointing to our path
            HANDLE hThread = CreateRemoteThread(hProc, nullptr, 0, (LPTHREAD_START_ROUTINE)loadLibAddr, loc, 0, nullptr);

            if (hThread) {
                // THE LIE DETECTOR: Wait for the thread to finish executing inside Tibia
                WaitForSingleObject(hThread, 5000); // Wait up to 5 seconds

                DWORD exitCode = 0;
                GetExitCodeThread(hThread, &exitCode);

                // LoadLibraryA returns the base address of the DLL if successful (which is never 0)
                if (exitCode != 0) {
                    std::cout << "\n[+] TRUE SUCCESS: DLL actually loaded into Tibia's memory!" << std::endl;
                }
                else {
                    std::cerr << "\n[-] FALSE SUCCESS: Thread started, but Tibia rejected the DLL." << std::endl;
                    std::cerr << "    Fix 1: Is the DLL actually named exactly 'KnightmareCore.dll'?" << std::endl;
                    std::cerr << "    Fix 2: Is your Injector compiled in x86 (32-bit) mode? It MUST be." << std::endl;
                }
                CloseHandle(hThread);
            }
            else {
                std::cerr << "[Loader] Error: CreateRemoteThread failed. Windows blocked it." << std::endl;
            }
        }
        CloseHandle(hProc);
    }
    else {
        std::cerr << "[Loader] Error: OpenProcess failed. RUN INJECTOR AS ADMIN!" << std::endl;
    }

    std::cout << "[Loader] Closing in 5 seconds..." << std::endl;
    Sleep(5000);
    return 0;
}