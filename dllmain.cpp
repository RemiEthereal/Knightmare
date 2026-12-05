#include <random>
#define NOMINMAX
#include <windows.h>
#include <shellapi.h>
#pragma comment(lib,"shell32.lib")
#include <commdlg.h>
#include <filesystem>
#pragma comment(lib,"comdlg32.lib")
#include <windowsx.h>
#include <tlhelp32.h>
#include <dwmapi.h>
#include <d3d11.h>
#pragma comment(lib, "d3d11.lib")
#pragma comment(lib, "dxgi.lib")
#pragma comment(lib, "dwmapi.lib")
#include <cstdint>
#include <array>
#include <optional>
#include <queue>
#include <tuple>
#include <functional>
#include "Tibia772Addresses.h"
#include "ItemCatalog.h"
#include "RoutePlanner.h"
#include "SessionStats.h"
#include "ActivityLog.h"
#include "DiscordAlarms.h"
#include "CharacterReport.h"
using Knightmare::DiscordAlarm;
static Knightmare::DiscordAlarms discordAlarms;

using Area = Knightmare::LogArea;
using Severity = Knightmare::LogLevel;

using Knightmare::SessionProgress;
using Knightmare::SessionSheet;
using Knightmare::Routing::FindPreviewRoute;
using Knightmare::Routing::RouteCells;
using Knightmare::Routing::RouteGrid;
using Knightmare::Routing::RouteStart;
using Knightmare::Routing::TileAccess;
#include <string>
#include <vector>
#include <deque>
#include <utility>
#include <map>
#include <algorithm>
#include <thread>
#include <atomic>
#include <mutex>
#include <condition_variable>
#include <ctime>
#include <cstdio>
#include <cstdlib>
#include <cstdarg>
#include <fstream>
#include <sstream>
#include <set>

#include "imgui/imgui.h"
#include "imgui/imgui_impl_win32.h"
#include "imgui/imgui_impl_dx11.h"
#include <charconv>
#include <string_view>
#include <iomanip>
#include "WaypointLua.h"

// ======================= DX11 GLOBALS =======================
static ID3D11Device* g_pd3dDevice = nullptr;
static ID3D11ShaderResourceView* overviewLandscape = nullptr;
static ID3D11DeviceContext* g_pd3dDeviceContext = nullptr;
static IDXGISwapChain* g_pSwapChain = nullptr;
static bool                     g_SwapChainOccluded = false;
static UINT                     g_ResizeWidth = 0;
static UINT                     g_ResizeHeight = 0;
static ID3D11RenderTargetView* g_mainRenderTargetView = nullptr;

// ======================= CUSTOM WINDOW MESSAGES =======================
#define WM_BOT_TURN (WM_APP + 103)
#define WM_BOT_WALK   (WM_APP + 100)
// Only Knightmare's own posted input participates in pause cancellation.
static constexpr UINT WM_INPUT_EPOCH = WM_APP + 106;
static constexpr UINT WM_BOT_ENTER = WM_APP + 107;
static constexpr UINT WM_BOT_ESCAPE = WM_APP + 108;
static constexpr UINT WM_BOT_CHARACTER = WM_APP + 109;

// ======================= BOT GLOBALS =======================
const uintptr_t BATTLELIST_START = Tibia772::BattleList + sizeof(DWORD); // First creature name.
HWND    g_tibia = NULL;
HWND    g_hMain = NULL;
static HMODULE g_hModule = NULL;
static std::string g_dllDir; // directory containing the DLL (with trailing backslash)

std::atomic<bool> g_attack{ false };
std::atomic<bool> g_light{ false };
std::atomic<bool> g_idle{ false };
std::atomic<bool> g_eat{ false };
std::atomic<bool> g_mana{ false };
std::atomic<bool> g_cavebot{ false };
std::atomic<bool> g_autoHeal{ false };
std::atomic<bool> g_debugMode{ false };

static std::atomic<bool> settingsReady{false};
static std::atomic<bool> g_running{ false };
static std::atomic<bool> g_uninjectRequest{ false };
static std::atomic<unsigned> automationEpoch{0}; // odd while paused
static thread_local std::optional<unsigned> workerEpoch;
static thread_local bool restoringOnDetach = false;
static bool Paused() { return (automationEpoch.load() & 1u) != 0; }
static bool ActionsAllowed() {
    const auto epoch = automationEpoch.load();
    return !(epoch & 1u) && (!workerEpoch || *workerEpoch == epoch);
}
static std::atomic<bool> pauseHotkeyReady{false};
static ATOM pauseHotkeyId{};
static void ToggleMasterPause();
static WNDPROC g_origTibiaWndProc = nullptr;

// Preserve FIFO ordering across the UI and worker producers. A delayed batch
// from before a pause cannot become valid again after the user resumes.
static bool PostGameAction(UINT message, WPARAM value = 0, LPARAM detail = 0) {
    static std::mutex queueMutex;
    static HWND destination = nullptr;
    static unsigned postedEpoch = 0;
    std::lock_guard<std::mutex> lock(queueMutex);
    const auto epoch = automationEpoch.load();
    const HWND window = g_tibia;
    if ((epoch & 1u) || (workerEpoch && *workerEpoch != epoch) || !window || !g_origTibiaWndProc) return false;
    if (window != destination || postedEpoch != epoch) {
        if (!PostMessage(window, WM_INPUT_EPOCH, epoch, 0)) return false;
        destination = window;
        postedEpoch = epoch;
    }
    return PostMessage(window, message, value, detail) != FALSE;
}
static thread_local bool g_cacheValid = false;

// Looter
std::atomic<bool>  g_looterEnabled{ false };
std::atomic<DWORD> g_mainBpItemId{ 2854 };
std::atomic<DWORD> g_goldBpItemId{ 2853 };
std::atomic<int>   g_mainContainerCI{ -1 };
std::atomic<int>   g_goldContainerCI{ -1 };
std::atomic<bool>  g_capLimitEnabled{ false };
std::atomic<int>   g_minCapThreshold{ 50 };

// Corpse auto-open
struct CorpseEntry { char name[64]; DWORD corpseId; };
struct PendingCorpse { char name[33]; int x, y, z; ULONGLONG queuedAt; DWORD knownCorpseId; int attempts; DWORD creature, owner; ULONGLONG started, sent; int openingCI = -1; };
std::vector<CorpseEntry>   g_corpseTable;
std::vector<PendingCorpse> g_corpseQueue;
std::mutex                 g_corpseMtx;

// Auto-Heal
enum HealOperator { OP_BELOW, OP_ABOVE };
enum HealMetric { MET_PERCENT, MET_TOTAL };
enum class HealAction { Spell, IntenseRune, UltimateRune };
static constexpr const char* healActions[]={"Spell","Intense healing rune","Ultimate healing rune"};
struct HealRule {
    char spell[64];
    int  value;
    HealOperator op;
    HealMetric   metric;
    int  manaCost;
    HealAction action=HealAction::Spell;
};
std::vector<HealRule> g_healRules;
std::mutex            g_healMtx;

// Custom Loot Filter
struct LootItem { char name[64]; DWORD id; };
std::vector<LootItem> g_customLootList;
std::mutex            g_lootMtx;

// Item name -> type ID lookup table (populated from items.srv on startup)
std::map<std::string, DWORD> g_itemNameTable;

// Targeting System
struct TargetEntry {
    char name[64];
    int  priority; // 1 = highest
};
std::vector<TargetEntry> g_targetList;
static void AssignTargetRanks(std::vector<TargetEntry>& targets) {
    int rank=1;
    for (auto& target:targets) target.priority=rank++;
}
std::mutex               g_targetMtx;
std::atomic<bool>        g_useTargetList{ false };

// Mana Trainer
char              g_manaSpell[64] = "utevo lux";
std::atomic<int>  g_manaCost{ 20 };
std::atomic<int>  g_manaPct{ 90 };
std::mutex        g_settingsMtx;

// Utility
std::atomic<DWORD> g_ropeItemId{ 3003 };
std::atomic<DWORD> g_shovelItemId{ 3457 };

// Training/Combat state
std::atomic<bool> g_trainingMode{ false };
std::atomic<int>  g_monstersOnScreen{ 0 };
std::atomic<int> g_adjacentTrainingTargets{0};
std::atomic<bool> g_inCombat{ false };


// Training lure spots and state machine
struct TrainSpot { int x, y, z; bool set; };
enum GoalMode { NoGoal, SkillGoal, TimeGoal, EitherGoal };
static bool HasSkillGoal(int mode) { return mode==SkillGoal || mode==EitherGoal; }
static bool HasTimeGoal(int mode) { return mode==TimeGoal || mode==EitherGoal; }
static constexpr const char* goalSkillNames[]={"Fist","Club","Sword","Axe","Distance","Shielding","Fishing","Magic level"};
static std::atomic<int> goalMode{NoGoal}, goalSkill{2}, goalLevel{50}, goalMinutes{60};
static std::atomic<DWORD> logoutOwner{0};
static std::atomic<bool> logoutRequested{false};
static std::atomic<ULONGLONG> onlineSeconds{0};
static const char* TrainingLogoutStatus() {
    if (logoutRequested) return "Logging out";
    if (g_inCombat) return "Goal reached - clearing nearby monsters";
    return "Goal reached - waiting for safe logout";
}
static constexpr UINT WM_TRAIN_LOGOUT=WM_APP+105;
static constexpr DWORD logoutBlocks=128|8192; // In-fight swords and protection-zone block.
struct TrainingSpots { TrainSpot training{}, lure{}; };
static TrainingSpots trainingSpots;
static std::mutex trainingSpotsMutex;

static TrainingSpots ReadTrainingSpots() {
    std::lock_guard<std::mutex> lock(trainingSpotsMutex);
    return trainingSpots;
}

static void SetTrainingSpots(TrainingSpots spots) {
    std::lock_guard<std::mutex> lock(trainingSpotsMutex);
    trainingSpots = spots;
}
static std::atomic<int> g_lureWaitMs{ 3000 }; // lure-spot wait time (ms); slider 1â€“120 s

enum TrainState {
    TS_IDLE, TS_AT_ANCHOR, TS_WAITING_RESPAWN,
    TS_WALKING_TO_LURE, TS_WAITING_AT_LURE, TS_WALKING_TO_ANCHOR
};
static std::atomic<TrainState> s_trainState = TS_IDLE;
static std::atomic<ULONGLONG> s_trainLureEnd = 0;
static std::atomic<ULONGLONG> s_trainRespawnEnd = 0;
static std::atomic<int> g_respawnWaitMs{ 30000 }; // anchor respawn wait (ms); slider 1â€“300 s
struct ScanDiagnostics {
    ULONGLONG sequence = 0;
    ULONGLONG completedAt = 0;
    int records = 0;
    int candidates = 0;
    int playerX = 0, playerY = 0, playerZ = 0;
};
static ScanDiagnostics g_lastScan;
static std::mutex g_scanDiagnosticsMutex;

static std::string FormatScanReport(const ScanDiagnostics& scan, bool enabled, ULONGLONG now) {
    std::ostringstream report;
    report << "Knightmare scan diagnostics\nAuto-attack at capture: " << (enabled ? "on" : "off") << '\n';
    if (scan.sequence == 0) {
        report << "No completed scan this session.\n";
    } else {
        report << "Player at last scan (X, Y, Z): " << scan.playerX << ", " << scan.playerY << ", " << scan.playerZ << '\n'
               << "Last completed scan: " << scan.sequence
               << "\nAge at capture (ms): " << (now - scan.completedAt)
               << "\nRecords before filtering: " << scan.records
               << "\nAttack candidates: " << scan.candidates << '\n';
    }
    return report.str();
}
constexpr int MAP_TILES_W = Knightmare::Routing::Width;
constexpr int MAP_TILES_H = Knightmare::Routing::Height;
const int CONT_SIDEBAR_W = 176;
const int BL_ENTRY_SIZE = 156;
const int MAX_SLOTS = 150;

const int EAT_INTERVAL_MS = 27000;
ULONGLONG g_lastMana = 0;
const int MANA_CAST_COOLDOWN_MS = 3000;
std::atomic<ULONGLONG> g_lastHeal{0};
const int HEAL_COOLDOWN_MS = 2000;
ULONGLONG g_lastAttack = 0;
ULONGLONG g_lastIdle = 0;
std::atomic<ULONGLONG> g_lastLoot{0};
ULONGLONG g_lastLight = 0;

DWORD g_lastTargetID = 0;
static char  g_lastTargetName[33] = {};
static int   g_lastTargetSavedX = 0, g_lastTargetSavedY = 0, g_lastTargetSavedZ = 0;


static std::atomic<ULONGLONG> sessionSeconds{0};

// Only the UI thread formats the timer, once per displayed second.
static const std::string& SessionTimeText() {
    static ULONGLONG lastSecond = 0;
    static std::string text = "00:00:00";
    const auto seconds = sessionSeconds.load(std::memory_order_relaxed);
    if (seconds != lastSecond) {
        text = Knightmare::FormatSessionTime(seconds);
        lastSecond = seconds;
    }
    return text;
}
static Knightmare::ActivityLog sessionLog;

std::atomic<int> g_level{ 0 };
std::atomic<int> g_levelPct{ 0 };
std::atomic<int> g_xpPerHour{ 0 };

std::atomic<int>  g_hungerSessionFed{ 0 };

ULONGLONG g_lastServerAction = 0;
ULONGLONG g_lastWalkTime = 0; // updated whenever the player's tile position changes
const int GLOBAL_COOLDOWN_MS = 250;
const int WALK_QUIET_MS = 500; // suppress loot/corpse packets for this many ms after each step
const int EAT_SERVER_COOLDOWN_MS = 2100;
const int CORPSE_LOAD_WAIT_MS = 800;  // wait for server to send container contents
const int LOOT_OPEN_RANGE = 5;     // max Chebyshev tiles from player to open a corpse
const int CORPSE_WAIT_MS = 1800;
static ULONGLONG g_lastEatServerAction = 0;

// Per-container open-time tracking for instant looting
constexpr int CONTAINER_COUNT = 16;
static bool      g_containerWasOpen[CONTAINER_COUNT] = {};
static ULONGLONG g_containerOpenedAt[CONTAINER_COUNT] = {};

// ======================= ADDRESSES =======================
const uintptr_t ADDR_SEND_MOVE_OBJECT = 0x00404DB0; // SendMoveObject â€” cdecl, opcode 0x78 pushed internally
const uintptr_t ADDR_USE_ITEM = 0x004056F0; // UseItem/OpenCorpse â€” cdecl(x,y,z,itemId,stackPos,containerIdx)
const uintptr_t ADDR_USE_ITEM_WITH = 0x004058F0; // Preferred VA in the verified Fibula client.
const uintptr_t ADDR_CLOSE_CONTAINER = 0;         // TODO: find address â€” close container packet for a given CI
const uintptr_t ADDR_EQUIP_BACKPACK = Tibia772::Backpack; // DWORD: item ID currently in the equipment backpack slot (0=empty)
const DWORD     ITEM_BAG = 2853;  // Small bag item type ID
const DWORD     ITEM_BACKPACK = 2854;  // Backpack item type ID

const uintptr_t ADDR_PLAYER_X = Tibia772::PlayerX;
const uintptr_t ADDR_PLAYER_Y = Tibia772::PlayerY;
const uintptr_t ADDR_PLAYER_Z = Tibia772::PlayerZ;
const uintptr_t ADDR_STATUS_FLAGS = Tibia772::StatusIcons;
const uintptr_t ADDR_ATTACK_ID = 0x005C681C;
const uintptr_t ADDR_SEND_ATTACK = 0x00408080; // ProtocolGame::SendAttack(DWORD creatureId)
const uintptr_t ADDR_XP = Tibia772::Experience;
const uintptr_t ADDR_MANA = Tibia772::Mana;
const uintptr_t ADDR_MAX_MANA = Tibia772::MaxMana;
const uintptr_t ADDR_HP = Tibia772::Health;
constexpr uintptr_t PLAYER_ID_RVA = Tibia772::PlayerId - Tibia772::PreferredImageBase; // Relative to the client executable.
const uintptr_t ADDR_MAX_HP = Tibia772::MaxHealth;
const uintptr_t ADDR_CAPACITY = Tibia772::Capacity;
const uintptr_t ADDR_MAGIC_LVL = Tibia772::MagicLevel;
const uintptr_t ADDR_MAGIC_PCT = 0x005C686C; // Existing Fibula value; compare with Tibia772::MagicLevelPercent.


const int  ATTACK_RANGE = 1;
const int  IDLE_TIMEOUT_MS = 300000;
const char* FRIENDLY[] = { "[Mother]", nullptr };

// Max food ticks before we consider the character "full" and skip eating
const int FOOD_MAX_TICKS = 1200;      // 20 minutes at 1 tick/second

// Tracked food â€” our own counter, starts at 0 each session.
// Incremented by FoodSeconds() when the bot eats; decremented 1/second.
// Not read from ADDR_FOOD â€” the game value drifts between clients.
static std::atomic<int> g_trackedFood{ 0 };
static ULONGLONG        g_lastFoodDecrement = 0;
static std::atomic<bool> limitEatingByFood{false};
std::atomic<int> g_eatThresholdPct{50}; // eat when tracked food falls below this % of 1200

constexpr uintptr_t CONTAINER_RVA = Tibia772::OpenContainers - Tibia772::PreferredImageBase;
const int CONTAINER_SIZE = 492;

struct BpType { const char* name; DWORD id; int slots; };
static constexpr BpType BACKPACKS[] = {
    {"Backpack", ITEM_BACKPACK, 20},
    {"Green backpack", 2865, 20},
    {"Yellow backpack", 2866, 20},
    {"Red backpack", 2867, 20},
    {"Purple backpack", 2868, 20},
    {"Blue backpack", 2869, 20},
    {"Grey backpack", 2870, 20},
    {"Golden backpack", 2871, 20},
    {"Camouflage backpack", 2872, 20},
    {"Bag", ITEM_BAG, 8},
    {"Green bag", 2857, 8},
    {"Yellow bag", 2858, 8},
    {"Red bag", 2859, 8},
    {"Purple bag", 2860, 8},
    {"Blue bag", 2861, 8},
    {"Grey bag", 2862, 8},
    {"Golden bag", 2863, 8},
    {"Camouflage bag", 2864, 8},
};


alignas(DWORD) static thread_local BYTE g_ContainerCache[CONTAINER_COUNT * CONTAINER_SIZE];
static BYTE g_publishedContainers[sizeof(g_ContainerCache)];
static bool g_publishedContainersValid = false;
static std::mutex g_containerSnapshotMutex;

static uintptr_t ContainerTableAddress() {
    static const auto base = reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr));
    return base ? base + CONTAINER_RVA : 0;
}

// ======================= FORWARD DECLARATIONS =======================
static void Log(Area area, const char* fmt, ...);
static void Log(Area area, Severity level, const char* fmt, ...);
static bool  VerifyBattlelist();
static bool  MemR(uintptr_t a, void* b, size_t s);
static bool  MemW(uintptr_t a, const void* b, size_t s);
static int   MemInt(uintptr_t a);
static DWORD MemDW(uintptr_t a);
bool    CreateDeviceD3D(HWND hWnd);
void    CleanupDeviceD3D();
HRESULT CreateRenderTarget();
void    CleanupRenderTarget();
LRESULT WINAPI WndProc(HWND hWnd, UINT msg, WPARAM wParam, LPARAM lParam);

// ======================= FOOD HELPERS =======================
static int FoodSeconds(DWORD id);
static const char* FoodName(DWORD id);

// ======================= CONTAINER HELPERS =======================
static const BpType* BackpackType(DWORD id) {
    for (const auto& pack : BACKPACKS)
        if (pack.id == id) return &pack;
    return nullptr;
}

static std::string BackpackLabel(DWORD id) {
    const auto* pack = BackpackType(id);
    return pack ? pack->name : "Item " + std::to_string(id);
}

// Prefer the numeric type: different colors can share the same client window title.
static DWORD ContainerType(const BYTE* record) {
    const DWORD id = *reinterpret_cast<const DWORD*>(record + 4);
    if (id) return id;
    char name[33]{};
    memcpy(name, record + 16, 32);
    const char* title = _strnicmp(name, "a ", 2) == 0 ? name + 2 : name;
    for (const auto& pack : BACKPACKS)
        if (_stricmp(title, pack.name) == 0) return pack.id;
    return 0;
}

static int BagCapacity(const BYTE* record) {
    const auto* pack = BackpackType(ContainerType(record));
    return pack ? pack->slots : 20;
}

// Slot is "active" if is_open != 0. When a container is closed the server clears this flag;
// item_count and name may linger as stale data so we do NOT use them for open-detection.
static bool ContainerSlotActive(const BYTE* buf) {
    return *(DWORD*)(buf + 0) != 0;
}

static bool IsValidContainerIndex(int ci) {
    return ci >= 0 && ci < CONTAINER_COUNT;
}

static bool MatchesBackpack(int ci, DWORD typeId) {
    if (!IsValidContainerIndex(ci) || !typeId) return false;
    const BYTE* record = g_ContainerCache + ci * CONTAINER_SIZE;
    if (!ContainerSlotActive(record)) return false;
    return ContainerType(record) == typeId;
}

static int FindContainerCI(int assignedCI, DWORD typeId, int excludeCI = -1) {
    if (assignedCI != excludeCI && MatchesBackpack(assignedCI, typeId)) return assignedCI;
    for (int ci = 0; ci < CONTAINER_COUNT; ++ci) {
        if (ci != excludeCI && MatchesBackpack(ci, typeId)) return ci;
    }
    return -1;
}

// Returns {ci, slot} for the first open container slot holding itemId, or {-1,-1} if not found.
static std::pair<int, int> FindItemInContainers(DWORD itemId) {
    for (int ci = 0; ci < CONTAINER_COUNT; ci++) {
        BYTE* buf = g_ContainerCache + ci * CONTAINER_SIZE;
        if (*(DWORD*)(buf + 0) == 0) continue;
        DWORD cnt = *(DWORD*)(buf + 56);
        if (cnt > (CONTAINER_SIZE - 60) / 12) continue;
        for (DWORD slot = 0; slot < cnt; slot++) {
            if (*(DWORD*)(buf + 60 + slot * 12) == itemId)
                return { ci, (int)slot };
        }
    }
    return { -1, -1 };
}

static bool IsGold(DWORD id) {
    return Knightmare::CoinValue(id) != 0;
}


// ======================= SPELL / INTERNAL CALL =======================
static void AttackInternal(DWORD creatureId) {
    if (!ActionsAllowed()) return;
    __try {
        __asm {
            push creatureId
            mov eax, ADDR_SEND_ATTACK
            call eax
            add esp, 4
        }
    }
    __except (EXCEPTION_EXECUTE_HANDLER) {}
}

static bool CastSpell(const char* spell) {
    if (!spell || !spell[0]) return false;
    for (const unsigned char* ch = reinterpret_cast<const unsigned char*>(spell); *ch; ++ch)
        if (!PostGameAction(WM_BOT_CHARACTER, *ch)) return false;
    return PostGameAction(WM_BOT_ENTER);
}

// ======================= DIRECT ITEM ACTIONS =======================
// Tibia position encoding used by all internal item functions.
// Ground item  â†’ x=worldX,    y=worldY,    z=worldZ
// Container    â†’ x=0xFFFF,    y=0x40|CI,   z=slotIndex
#pragma pack(push, 1)
struct TibiaPos { WORD x; WORD y; BYTE z; };
#pragma pack(pop)

static TibiaPos ContainerPos(int ci, int slot) {
    return { 0xFFFF, (WORD)(0x40 | ci), (BYTE)slot };
}

// Asm trampolines â€” __asm must NOT be inside a __try block in MSVC x86.
// These bare functions do the actual call; wrappers below add the SEH guard.
//
// SendMoveObject â€” cdecl, opcode 0x78 (pushed internally by the function).
// 9 DWORD args confirmed from live stack dump. Source before destination.
// Full layout: fromX, fromY, fromZ, itemId, fromStackPos, toX, toY, toZ, count
// Note: fromStackPos for container items is typically 0; count is the stack size to move.
static void __declspec(noinline) AsmCallMove(DWORD addr,
    DWORD fromX, DWORD fromY, DWORD fromZ,
    DWORD itemId, DWORD fromStackPos,
    DWORD toX, DWORD toY, DWORD toZ,
    DWORD count)
{
    __asm {
        push count        // arg9
        push toZ          // arg8
        push toY          // arg7
        push toX          // arg6
        push fromStackPos // arg5
        push itemId       // arg4
        push fromZ        // arg3
        push fromY        // arg2
        push fromX        // arg1
        mov  eax, addr
        call eax
        add  esp, 36
    }
}

// UseItem (0x004056F0) â€” cdecl, 6 args: x, y, z, itemId, stackPos, containerIdx
// If the function turns out to be __stdcall, remove the `add esp, 24` line.
static void __declspec(noinline) AsmCallUse(DWORD addr,
    DWORD x, DWORD y, DWORD z,
    DWORD itemId, DWORD stackPos, DWORD containerIdx)
{
    __asm {
        push containerIdx // arg6
        push stackPos     // arg5
        push itemId       // arg4
        push z            // arg3
        push y            // arg2
        push x            // arg1
        mov  eax, addr
        call eax
        add  esp, 24
    }
}

// UseItemWith (0x83) â€” cdecl, 10 args: fromX,fromY,fromZ,fromItemId,fromStackPos,toX,toY,toZ,toItemId,toStackPos
static void __declspec(noinline) AsmCallUseWith(DWORD addr,
    DWORD fromX, DWORD fromY, DWORD fromZ, DWORD fromItemId, DWORD fromStackPos,
    DWORD toX, DWORD toY, DWORD toZ, DWORD toItemId, DWORD toStackPos)
{
    __asm {
        push toStackPos   // arg10
        push toItemId     // arg9
        push toZ          // arg8
        push toY          // arg7
        push toX          // arg6
        push fromStackPos // arg5
        push fromItemId   // arg4
        push fromZ        // arg3
        push fromY        // arg2
        push fromX        // arg1
        mov  eax, addr
        call eax
        add  esp, 40
    }
}

// MoveItemDirect â€” sends MoveObject packet (0x78) via game's internal SendMoveObject.
// stackPos: for container items typically 0 (server uses fromX/Y/Z to identify the item).
// count: number of items to move (full stack = actual stack size).
static void MoveItemDirect(TibiaPos from, TibiaPos to, WORD itemId, BYTE stackPos, BYTE count) {
    if (!ActionsAllowed()) return;
    if (!ADDR_SEND_MOVE_OBJECT) return;
    bool threw = false;
    __try {
        AsmCallMove((DWORD)ADDR_SEND_MOVE_OBJECT,
            (DWORD)from.x, (DWORD)from.y, (DWORD)from.z,
            (DWORD)itemId, (DWORD)stackPos,
            (DWORD)to.x, (DWORD)to.y, (DWORD)to.z,
            (DWORD)count);
    }
    __except (EXCEPTION_EXECUTE_HANDLER) { threw = true; }
    if (threw)
        Log(Area::Looter, Severity::Error, "Item move failed. Collection could not be confirmed.");
}

// UseItemDirect â€” calls game's UseItem (packet 0x82).
// pos: ContainerPos(ci,slot) for bag/inventory items, or {worldX,worldY,worldZ} for ground items.
// stackPos: 0 for topmost item on tile / only item in container slot.
// containerIdx: target container slot for opened containers (0 = first available).
static void UseItemDirect(TibiaPos pos, WORD itemId, BYTE stackPos, BYTE containerIdx = 0) {
    if (!ActionsAllowed()) return;
    if (!ADDR_USE_ITEM) return;
    __try {
        AsmCallUse((DWORD)ADDR_USE_ITEM,
            (DWORD)pos.x, (DWORD)pos.y, (DWORD)pos.z,
            (DWORD)itemId, (DWORD)stackPos, (DWORD)containerIdx);
    }
    __except (EXCEPTION_EXECUTE_HANDLER) {}
}

// UseItemWithDirect â€” calls game's UseItemWith (packet 0x83).
// from: ContainerPos(ci,slot) for inventory items; fromItemId/fromStackPos identify the item there.
// The target stack index comes from the same tile snapshot as its item ID.
static bool UseItemWithDirect(TibiaPos from, WORD fromItemId, BYTE fromStackPos,
    TibiaPos to, WORD toItemId, BYTE toStackPos)
{
    if (!ActionsAllowed()) return false;
    const uintptr_t base = reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr));
    if (!base) return false;
    const DWORD address = static_cast<DWORD>(base + (ADDR_USE_ITEM_WITH - Tibia772::PreferredImageBase));
    __try {
        AsmCallUseWith(address,
            (DWORD)from.x, (DWORD)from.y, (DWORD)from.z, (DWORD)fromItemId, (DWORD)fromStackPos,
            (DWORD)to.x, (DWORD)to.y, (DWORD)to.z, (DWORD)toItemId, (DWORD)toStackPos);
    }
    __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
    return true;
}

static void CloseContainerDirect(int ci) {
    // TODO: call ADDR_CLOSE_CONTAINER once the address is found.
    // Currently logs only so the logic wiring is in place.
    (void)ci;
    static bool reported = false;
    if (g_debugMode && !reported) {
        Log(Area::Looter, Severity::Detail, "Empty corpse containers stay open for reuse.");
        reported = true;
    }
}

// ======================= WALK SUBCLASS =======================
static std::atomic<int> g_observedFacing{-1};
static constexpr WORD cardinalKeys[]={VK_UP,VK_RIGHT,VK_DOWN,VK_LEFT};

// Name changes run on the client window thread, alongside battle-list updates.
static DWORD GetLocalPlayerId();
static constexpr UINT WM_SLIME_MARK=WM_APP+104;
static std::atomic<DWORD> markedSlimeId{0};
static DWORD markerOwner=0;
static char originalSlimeName[32]{};
static char markedSlimeName[32]{};
static uintptr_t LocateSlimeName(DWORD id) {
    if (!id) return 0;
    for (int slot=0;slot<MAX_SLOTS;++slot) {
        const uintptr_t name=BATTLELIST_START+slot*BL_ENTRY_SIZE;
        if (MemDW(name-4)==id) return name;
    }
    return 0;
}
static bool ClearSlimeMark() {
    const uintptr_t address=LocateSlimeName(markedSlimeId.load());
    char current[32]{};
    if (address && MemR(address,current,sizeof(current)) &&
        !memcmp(current,markedSlimeName,sizeof(current)) &&
        !MemW(address,originalSlimeName,sizeof(originalSlimeName))) return false;
    markedSlimeId=0;
    markerOwner=0;
    return true;
}
static std::mutex markerCorrectionMutex;
static std::vector<std::pair<DWORD,DWORD>> markerCorrections;
static void MarkSelectedSlime(DWORD id,DWORD selectedBy) {
    if (!id) {
        std::lock_guard<std::mutex> lock(markerCorrectionMutex);
        const DWORD previous=markedSlimeId.load(), owner=markerOwner;
        if (previous && ClearSlimeMark()) markerCorrections.emplace_back(owner,previous);
        return;
    }
    const DWORD player=GetLocalPlayerId();
    if (!player || player!=selectedBy || MemDW(Tibia772::ConnectionStatus)!=8) return;
    const DWORD previous=markedSlimeId.load();
    if (previous==id && markerOwner==player) return;
    const uintptr_t address=LocateSlimeName(id);
    char name[33]{},label[32]{};
    BYTE hp=0;
    if (!address || !MemR(address,name,32) || _stricmp(name,"Slime") ||
        !MemR(address+128,&hp,1) || !hp) return;
    snprintf(label,sizeof(label),"[M] %s",name);
    if (!MemW(address,label,sizeof(label))) return;
    const DWORD previousOwner=markerOwner;
    if (!ClearSlimeMark()) {
        MemW(address,name,32);
        return;
    }
    memcpy(originalSlimeName,name,32);
    memcpy(markedSlimeName,label,sizeof(label));
    markerOwner=player;
    {
        std::lock_guard<std::mutex> lock(markerCorrectionMutex);
        if (previous && previousOwner==player) markerCorrections.emplace_back(player,previous);
        markedSlimeId=id;
        if (ActionsAllowed() && MemDW(ADDR_ATTACK_ID)==id) {
            const DWORD cleared=0;
            MemW(ADDR_ATTACK_ID,&cleared,sizeof(cleared));
            AttackInternal(0);
        }
    }
}
static void RefreshSlimeMark() {
    const DWORD id=markedSlimeId.load();
    if (!id) return;
    static ULONGLONG next=0;
    const auto now=GetTickCount64();
    if (now<next) return;
    next=now+250;
    const uintptr_t address=LocateSlimeName(id);
    char name[33]{};
    BYTE hp=0;
    if (GetLocalPlayerId()!=markerOwner || MemDW(Tibia772::ConnectionStatus)!=8 ||
        !address || !MemR(address,name,32) || !MemR(address+128,&hp,1) || !hp) {
        ClearSlimeMark();
    } else if (!_stricmp(name,"Slime")) {
        MemW(address,markedSlimeName,sizeof(markedSlimeName));
    } else if (memcmp(name,markedSlimeName,32)) {
        ClearSlimeMark();
    }
}
static LRESULT CALLBACK BotSubclassProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    static thread_local unsigned deliveryEpoch = 0;
    if (msg == WM_INPUT_EPOCH) {
        deliveryEpoch = static_cast<unsigned>(wParam);
        return 0;
    }
    if (msg == WM_KEYDOWN && wParam == VK_PAUSE && !pauseHotkeyReady) {
        if (!(lParam & (1L << 30))) ToggleMasterPause();
        return 0;
    }
    const bool ownInput = msg == WM_BOT_WALK || msg == WM_BOT_TURN || msg == WM_TRAIN_LOGOUT ||
                          msg == WM_SLIME_MARK || msg == WM_BOT_ENTER || msg == WM_BOT_ESCAPE || msg == WM_BOT_CHARACTER;
    const auto epoch = automationEpoch.load();
    // An explicit detach still restores the original slime label.
    const bool restoringMark = msg == WM_SLIME_MARK && !wParam && g_uninjectRequest;
    if (ownInput && ((epoch & 1u) || deliveryEpoch != epoch) && !restoringMark) return 0;
    if (msg == WM_BOT_CHARACTER)
        return CallWindowProc(g_origTibiaWndProc, hwnd, WM_CHAR, wParam, 0);
    if (msg == WM_BOT_ENTER || msg == WM_BOT_ESCAPE) {
        const WPARAM key = msg == WM_BOT_ENTER ? VK_RETURN : VK_ESCAPE;
        const LPARAM down = msg == WM_BOT_ENTER ? (1 | (0x1C << 16)) : 1;
        CallWindowProc(g_origTibiaWndProc, hwnd, WM_KEYDOWN, key, down);
        // Direct calls bypass TranslateMessage, including its carriage return for Enter.
        if (msg == WM_BOT_ENTER) CallWindowProc(g_origTibiaWndProc, hwnd, WM_CHAR, L'\r', down);
        CallWindowProc(g_origTibiaWndProc, hwnd, WM_KEYUP, key, down | 0xc0000000UL);
        return 0;
    }
    if (msg==WM_SLIME_MARK) {
        if (restoringMark) restoringOnDetach = true;
        MarkSelectedSlime(static_cast<DWORD>(wParam),static_cast<DWORD>(lParam));
        if (restoringMark) restoringOnDetach = false;
        return 0;
    }
    if (!(epoch & 1u) && markedSlimeId.load()) RefreshSlimeMark();
    if (msg==WM_KEYDOWN && (GetKeyState(VK_CONTROL)&0x8000)) {
        for (int i=0;i<4;++i) if (wParam==cardinalKeys[i]) g_observedFacing=i;
    }

    if (logoutOwner && (msg==WM_BOT_WALK || msg==WM_BOT_TURN)) return 0;
    if (msg==WM_BOT_TURN || msg==WM_TRAIN_LOGOUT) {
        const bool logout=msg==WM_TRAIN_LOGOUT;
        if (logout) {
            DWORD flags=0;
            if (!g_trainingMode || !wParam || logoutOwner!=wParam || MemDW(Tibia772::ConnectionStatus)!=8 || GetLocalPlayerId()!=wParam ||
                !MemR(ADDR_STATUS_FLAGS,&flags,sizeof(flags)) || (flags & logoutBlocks)) return 0;
        } else if (wParam>=4) return 0;
        BYTE keys[256]{};
        if (!GetKeyboardState(keys)) return 0;
        BYTE saved[256]; memcpy(saved,keys,sizeof(keys));
        keys[VK_CONTROL]|=0x80; keys[VK_LCONTROL]|=0x80;
        if (!SetKeyboardState(keys)) return 0;
        const WORD vk=logout ? 'L' : cardinalKeys[wParam];
        const LPARAM down=1 | (MapVirtualKeyW(vk,MAPVK_VK_TO_VSC)<<16) | (logout ? 0 : (1L<<24));
        CallWindowProc(g_origTibiaWndProc,hwnd,WM_KEYDOWN,vk,down);
        CallWindowProc(g_origTibiaWndProc,hwnd,WM_KEYUP,vk,down|0xc0000000UL);
        SetKeyboardState(saved);
        if (logout && !logoutRequested.exchange(true))
            Log(Area::Trainer, "Delivered the logout shortcut to the game window.");
        return 1;
    }    if (msg == WM_BOT_WALK) {
        WPARAM vk = 0; BYTE sc = 0; bool ext = false;
        switch (wParam) {
        case 0: vk = VK_UP;      sc = 0x48; ext = true;  break; // N
        case 1: vk = VK_DOWN;    sc = 0x50; ext = true;  break; // S
        case 2: vk = VK_LEFT;    sc = 0x4B; ext = true;  break; // W
        case 3: vk = VK_RIGHT;   sc = 0x4D; ext = true;  break; // E
        case 4: vk = VK_NUMPAD9; sc = 0x49; ext = false; break; // NE
        case 5: vk = VK_NUMPAD3; sc = 0x51; ext = false; break; // SE
        case 6: vk = VK_NUMPAD1; sc = 0x4F; ext = false; break; // SW
        case 7: vk = VK_NUMPAD7; sc = 0x47; ext = false; break; // NW
        }
        if (vk) {
            LPARAM dn = 1 | ((LPARAM)sc << 16);
            if (ext) dn |= (1UL << 24);
            LPARAM up = dn | (1UL << 30) | (1UL << 31);
            CallWindowProc(g_origTibiaWndProc, hwnd, WM_KEYDOWN, vk, dn);
            CallWindowProc(g_origTibiaWndProc, hwnd, WM_KEYUP, vk, up);
        }
        return 0;
    }


    return CallWindowProc(g_origTibiaWndProc, hwnd, msg, wParam, lParam);
}

static void InstallWalkSubclass(HWND hwnd) {
    if (!hwnd) return;
    if ((WNDPROC)GetWindowLongPtr(hwnd, GWLP_WNDPROC) != BotSubclassProc)
        g_origTibiaWndProc = (WNDPROC)SetWindowLongPtr(hwnd, GWLP_WNDPROC, (LONG_PTR)BotSubclassProc);
}

static void RemoveWalkSubclass(HWND hwnd) {
    if (!hwnd || !g_origTibiaWndProc) return;
    if ((WNDPROC)GetWindowLongPtr(hwnd, GWLP_WNDPROC) == BotSubclassProc)
        SetWindowLongPtr(hwnd, GWLP_WNDPROC, (LONG_PTR)g_origTibiaWndProc);
    g_origTibiaWndProc = NULL;
}

static bool QueueWalk(WPARAM dir) {
    return dir <= 7 && g_tibia && g_origTibiaWndProc && PostGameAction(WM_BOT_WALK, dir);
}

// ======================= WAYPOINTS =======================
enum WPType { WPT_STAND, WPT_NODE, WPT_WAIT, WPT_ROPE, WPT_SHOVEL, WPT_USE, WPT_TURN,
              WPT_HOLE=8, WPT_LADDER, WPT_LABEL, WPT_SCRIPT, WPT_MACHETE };
struct Waypoint {
    int x, y, z; WPType type; int radius; int targetX, targetY;
    std::string text;
    bool awaitingFloor = false;
    ULONGLONG finalStepAt = 0;
    int ladderAttempts = 0;
};

static int ArrivalRadius(const Waypoint& wp) {
    return wp.type == WPT_NODE ? 1 : 0;
}

constexpr WORD ITEM_MACHETE = 3308, ITEM_HEAVY_MACHETE = 3330;
std::vector<Waypoint> g_waypoints;
int g_currentWaypoint = 0;
static bool waypointRedirected=false; // Protected by g_wpMtx.
std::mutex g_wpMtx;

const char* GetWpTypeName(WPType type) {
    switch (type) {
    case WPT_STAND:  return "Stand";
    case WPT_NODE:   return "Node";
    case WPT_WAIT:   return "Wait";
    case WPT_ROPE:   return "Rope";
    case WPT_SHOVEL: return "Shovel";
    case WPT_USE:    return "Use";
    case WPT_TURN:   return "Turn";

    case WPT_HOLE: return "Hole";
    case WPT_LADDER: return "Ladder";
    case WPT_LABEL: return "Label";
    case WPT_SCRIPT: return "Script";
    case WPT_MACHETE: return "Machete";
    default:         return "Unknown";
    }
}

void AddWaypoint(int x, int y, int z, WPType type, int radius = 0, int tx = 0, int ty = 0, std::string text = {}) {
    std::lock_guard<std::mutex> lock(g_wpMtx);
    g_waypoints.push_back({ x,y,z,type,type==WPT_NODE ? 1 : radius,tx,ty,std::move(text) });
}

// Caller holds g_wpMtx. Keep the active waypoint and its in-flight state together.
static void ReorderWaypoint(int from,int to) {
    if (from==to) return;
    auto first=g_waypoints.begin();
    if (from<to) std::rotate(first+from,first+from+1,first+to+1);
    else std::rotate(first+to,first+from,first+from+1);
    if (!g_cavebot) g_currentWaypoint=0;
    else if (g_currentWaypoint==from) g_currentWaypoint=to;
    else if (from<g_currentWaypoint && g_currentWaypoint<=to) --g_currentWaypoint;
    else if (to<=g_currentWaypoint && g_currentWaypoint<from) ++g_currentWaypoint;
}
static void MoveSelectedWaypoint(int& selected,int direction) {
    std::lock_guard<std::mutex> lock(g_wpMtx);
    const int to=selected+direction,count=static_cast<int>(g_waypoints.size());
    if (selected<0 || selected>=count || to<0 || to>=count) return;
    ReorderWaypoint(selected,to);
    selected=to;
}
static void DeleteSelectedWaypoint(int& selected) {
    std::lock_guard<std::mutex> lock(g_wpMtx);
    if (selected < 0 || selected >= static_cast<int>(g_waypoints.size())) return;
    g_waypoints.erase(g_waypoints.begin() + selected);
    const int remaining = static_cast<int>(g_waypoints.size());
    if (selected < g_currentWaypoint) --g_currentWaypoint;
    if (g_currentWaypoint >= remaining) g_currentWaypoint = 0;
    selected = std::min(selected, remaining - 1);
}

void ClearWaypoints() {
    std::lock_guard<std::mutex> lock(g_wpMtx);
    g_waypoints.clear();
    g_currentWaypoint = 0;
    Log(Area::Walker, "All waypoints cleared.");
}

// ======================= MEMORY HELPERS =======================
static bool MemR(uintptr_t a, void* b, size_t s) {
    __try { memcpy(b, reinterpret_cast<const void*>(a), s); return true; }
    __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
}
static bool MemW(uintptr_t a, const void* b, size_t s) {
    if (!ActionsAllowed() && !restoringOnDetach) return false;
    __try {
        memcpy(reinterpret_cast<void*>(a), b, s);
        return true;
    }
    __except (EXCEPTION_EXECUTE_HANDLER) {
        // Page might be write-protected; try temporarily making it writable.
        DWORD oldProt = 0;
        if (!VirtualProtect(reinterpret_cast<void*>(a), s, PAGE_EXECUTE_READWRITE, &oldProt))
            return false;
        __try { memcpy(reinterpret_cast<void*>(a), b, s); }
        __except (EXCEPTION_EXECUTE_HANDLER) {
            VirtualProtect(reinterpret_cast<void*>(a), s, oldProt, &oldProt);
            return false;
        }
        VirtualProtect(reinterpret_cast<void*>(a), s, oldProt, &oldProt);
        return true;
    }
}
static int   MemInt(uintptr_t a) { int v = 0; MemR(a, &v, 4); return v; }
static DWORD MemDW(uintptr_t a) { DWORD v = 0; MemR(a, &v, 4); return v; }

static DWORD GetLocalPlayerId() {
    static const auto base = reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr));
    return base ? MemDW(base + PLAYER_ID_RVA) : 0;
}

// ======================= LOGGING =======================
static std::filesystem::path LogFolder() { return std::filesystem::path(g_dllDir) / "Logs"; }
static void AppendLog(Area area, Severity level, const char* fmt, va_list args) {
    char message[2048];
    if (vsnprintf_s(message, sizeof(message), _TRUNCATE, fmt, args) < 0)
        strcpy_s(message + sizeof(message) - 4, 4, "...");
    const auto entry = sessionLog.Add(area, level, message);
    OutputDebugStringA((entry->line + "\n").c_str());
}
static void Log(Area area, const char* fmt, ...) {
    va_list args;
    va_start(args, fmt);
    AppendLog(area, Severity::Info, fmt, args);
    va_end(args);
}
static void Log(Area area, Severity level, const char* fmt, ...) {
    if (level == Severity::Detail && !g_debugMode) return;
    va_list args;
    va_start(args, fmt);
    AppendLog(area, level, fmt, args);
    va_end(args);
}

// ======================= BATTLELIST =======================
static bool VerifyBattlelist() {
    DWORD first = MemDW(BATTLELIST_START - 4);
    return (first > 0 && first < 0xFFFF);
}

struct Creature {
    DWORD  id;
    char   name[33];
    int    x, y, z;
    int    hpPct;
};

// ReadCreature reads directly from live game memory (no bulk cache).
// Individual MemR calls are each SEH-wrapped so a single bad slot can't crash.
static bool ReadCreature(int slot, Creature& out) {
    if (slot < 0 || slot >= MAX_SLOTS) return false;
    uintptr_t nameAddr = BATTLELIST_START + (uintptr_t)(slot * BL_ENTRY_SIZE);
    DWORD id = 0;
    if (!MemR(nameAddr - 4, &id, 4) || id == 0) return false;
    out.id = id;
    memset(out.name, 0, sizeof(out.name));
    MemR(nameAddr, out.name, 32);
    // Combat, loot and session statistics use the creature's original name.
    if (id==markedSlimeId.load() && !_stricmp(out.name,"[M] Slime"))
        memmove(out.name,out.name+4,strlen(out.name+4)+1);
    MemR(nameAddr + 32, &out.x, 4);
    MemR(nameAddr + 36, &out.y, 4);
    MemR(nameAddr + 40, &out.z, 4);
    BYTE hp = 0;
    if (!MemR(nameAddr + 128, &hp, 1)) return false;
    out.hpPct = hp;
    return true;
}


static void QueueCorpse(DWORD creature, const char* name, int x, int y, int z, bool verifyTile = false); // defined after TickLoot

// ======================= BOT TICK: ATTACK =======================
static bool CanApproachTarget(int px,int py,int pz,int x,int y,DWORD creatureId);
static int TargetPriority(const char* name, DWORD id) {
    if (id && id==markedSlimeId.load()) return -1;
    std::lock_guard<std::mutex> lock(g_targetMtx);
    const bool training=g_trainingMode.load();
    if (training && (id<0x40000000u || id>=0x80000000u)) return -1;
    int wildcard=-1;
    for (const auto& entry:g_targetList) {
        if (_stricmp(entry.name,name)==0) return entry.priority;
        if (strcmp(entry.name,"*")==0) wildcard=entry.priority;
    }
    if (wildcard>=0)
        for (const auto& entry:g_corpseTable)
            if (_stricmp(entry.name,name)==0) return wildcard;
    if (training) return static_cast<int>(g_targetList.size()) + 1;
    return -1;
}
// Owned by the bot thread. Keep protection across mark changes and training pauses.
static std::set<DWORD> protectedMothers;
static void ProtectMarkedSlime(DWORD player) {
    static DWORD owner=0;
    DWORD mother=0;
    if (owner!=player) {
        protectedMothers.clear();
        owner=player;
    }
    {
        std::lock_guard<std::mutex> lock(markerCorrectionMutex);
        for (const auto& correction:markerCorrections)
            if (correction.first==player) protectedMothers.erase(correction.second);
        markerCorrections.clear();
        mother=markedSlimeId.load();
    }
    if (!player) return;
    if (mother) protectedMothers.insert(mother);
    if (protectedMothers.empty()) return;
    const DWORD active=MemDW(ADDR_ATTACK_ID);
    if (active && protectedMothers.count(active)) {
        const DWORD cleared=0;
        MemW(ADDR_ATTACK_ID,&cleared,sizeof(cleared));
        AttackInternal(0);
    }
    if (protectedMothers.count(g_lastTargetID)) {
        g_lastTargetID=0;
        g_lastTargetName[0]=0;
        g_inCombat=false;
    }
}
// Bot-thread state, scoped to the character that attempted the pursuit.
static DWORD stalledTarget = 0, stalledOwner = 0;
static ULONGLONG stalledUntil = 0;
static void TickAttack(bool clearingForLogout=false) {
    const bool training=g_trainingMode.load();
    ProtectMarkedSlime(GetLocalPlayerId());
    if (!g_attack && !clearingForLogout) {
        if (g_lastTargetID && MemDW(ADDR_ATTACK_ID)==g_lastTargetID) AttackInternal(0);
        g_lastTargetID=0;
        g_lastTargetName[0]=0;
        g_inCombat=false;
        return;
    }

    ULONGLONG now = GetTickCount64();
    if (now - g_lastAttack < 500) return;

    int px = MemInt(ADDR_PLAYER_X);
    int py = MemInt(ADDR_PLAYER_Y);
    int pz = MemInt(ADDR_PLAYER_Z);
    if (px < 100) return;

    const DWORD localId = GetLocalPlayerId();
    if (!localId) return;

    // Keep an established attack through one transient map/route mismatch.
    static DWORD confirmedTarget=0, confirmedOwner=0;
    static ULONGLONG confirmedAt=0;
    const DWORD activeTarget=MemDW(ADDR_ATTACK_ID);
    struct Cand { DWORD id; int hp; int dist; int priority; int x, y, z; char name[33]; bool reachable; };
    std::vector<Cand> cands;
    int blTotal = 0;
    g_lastAttack=now;

    // Ghost filter: only attack creatures seen alive on the PREVIOUS tick too.
    // Stale battlelist entries with non-zero hp appear for exactly 1 tick then vanish.
    // Real creatures persist across ticks, so requiring 2 consecutive sightings
    // eliminates ghost targets without any perceptible delay to normal targeting.
    static std::set<DWORD> s_seenLastTick;
    std::set<DWORD> s_seenThisTick;

    // Server-rejection blacklist â€” if the game clears ADDR_ATTACK_ID while we still have
    // a target set, the server doesn't recognise that creature. Blacklist it for 30s so
    // we don't keep targeting (and spamming attack packets for) a ghost creature.
    static std::set<DWORD> s_rejectedIds;
    static std::map<DWORD, int> s_attackFails;
    static ULONGLONG s_rejectedClearTime = 0;
    if (now - s_rejectedClearTime > 30000) {
        s_rejectedIds.clear();
        s_attackFails.clear();
        s_rejectedClearTime = now;
    }

    // Detect rejection: ADDR_ATTACK_ID was cleared by the game while we had a target.
    // IMPORTANT: the game also clears ADDR_ATTACK_ID when a creature dies naturally, so we
    // must distinguish death (hpPct==0 still in battlelist) from a true ghost rejection.
    // Only blacklist if the target is NOT confirmed dead in the battlelist.
    if (g_lastTargetID != 0 && MemDW(ADDR_ATTACK_ID) == 0) {
        // Only blacklist if the creature has completely vanished from the battlelist.
        // A creature still present (alive OR dead with hp==0) is a real server-known
        // entity â€” clearing ADDR_ATTACK_ID for it is a natural target-clear (creature
        // died, moved away, server state change), NOT a ghost rejection.
        bool foundInBattlelist = false;
        bool isDead = false;
        for (int i = 0; i < MAX_SLOTS; i++) {
            uintptr_t na = BATTLELIST_START + (uintptr_t)(i * BL_ENTRY_SIZE);
            if (MemDW(na - 4) == g_lastTargetID) {
                foundInBattlelist = true;
                BYTE hp = 0; MemR(na + 128, &hp, 1);
                if (hp == 0) isDead = true;
                break;
            }
        }
        if (!foundInBattlelist) {
            Log(Area::Combat, "%s disappeared from the creature list. Temporarily skipping that target.", g_lastTargetName);
            QueueCorpse(g_lastTargetID, g_lastTargetName, g_lastTargetSavedX, g_lastTargetSavedY, g_lastTargetSavedZ, true);
            s_rejectedIds.insert(g_lastTargetID);
        }
        else if (!isDead) {
            s_attackFails[g_lastTargetID]++;
            if (s_attackFails[g_lastTargetID] >= 3) {
                Log(Area::Combat, Severity::Warning, "The attack target cleared three times while %s was still listed alive. Temporarily skipping it.", g_lastTargetName);
                s_rejectedIds.insert(g_lastTargetID);
            }
        }
        g_lastTargetID = 0;
        g_inCombat = false;
    }

    for (int i = 0; i < MAX_SLOTS; i++) {
        Creature c;
        if (!ReadCreature(i, c)) continue;
        blTotal++;
        if (c.name[0] == '\0') continue;          // zeroed name â€” invalid slot
        if (c.x < 100 || c.y < 100) continue;     // position sanity â€” ghost entries often have (0,0,z)
        if (c.z != pz) continue;
        if (c.hpPct <= 0) {
            // Detect our target dying while its battlelist entry is still valid
            if (c.id == g_lastTargetID) {
                QueueCorpse(c.id, c.name, c.x, c.y, c.z);
                g_lastTargetID = 0;
                g_lastTargetName[0] = 0;
            }
            continue;
        }

        // Viewport bounds: Tibia renders 15Ã—11 tiles (player Â±7 X, Â±5 Y).
        // Any creature with BL coords outside this cannot be on the visible map â€”
        // its position data is stale from when it was last in range. This is the
        // structural permanent fix for ghost entries; no heuristic can beat it.
        if (abs(c.x - px) > 7 || abs(c.y - py) > 5) continue;

        s_seenThisTick.insert(c.id); // alive, correct floor, inside viewport

        // Must have been seen alive last tick too â€” single-tick appearances are ghosts
        if (!s_seenLastTick.count(c.id)) continue;

        // Skip creatures the server has previously rejected as attack targets
        if (s_rejectedIds.count(c.id)) continue;
        if (!training && !clearingForLogout && g_cavebot && c.id == stalledTarget &&
            localId == stalledOwner && now < stalledUntil &&
            std::max(abs(c.x-px), abs(c.y-py)) > 1) continue;

        if (c.id == localId) continue;

        // Skip friendly names
        bool friendly = false;
        for (int f = 0; f < (int)_countof(FRIENDLY) - 1; f++) if (strstr(c.name, FRIENDLY[f])) { friendly = true; break; }
        if (friendly) continue;

        int dist = std::max(abs(c.x - px), abs(c.y - py));


        if (protectedMothers.count(c.id) || c.id==markedSlimeId.load()) continue;
        if (clearingForLogout) {
            if (dist>1 || c.id<0x40000000 || c.id>=0x80000000) continue;
        }
        const int priority=clearingForLogout ? 1 : TargetPriority(c.name,c.id);
        if (priority<0) continue;
        const bool reachable=CanApproachTarget(px,py,pz,c.x,c.y,c.id);
        const bool keepActive=c.id==activeTarget && c.id==g_lastTargetID &&
            c.id==confirmedTarget && localId==confirmedOwner && now-confirmedAt<1000;
        if (!reachable && !keepActive) continue;
        Cand cand{};
        cand.reachable=reachable;
        cand.hp=c.hpPct; cand.id=c.id; cand.dist=dist; cand.priority=priority;
        cand.x = c.x; cand.y = c.y; cand.z = c.z;
        strncpy_s(cand.name, c.name, 32);
        cands.push_back(cand);
    }

    s_seenLastTick = std::move(s_seenThisTick); // promote for next tick's ghost check

    {
        std::lock_guard<std::mutex> lock(g_scanDiagnosticsMutex);
        g_lastScan = { g_lastScan.sequence + 1, GetTickCount64(), blTotal, static_cast<int>(cands.size()), px, py, pz };
    }

    if (cands.empty()) {
        if (g_lastTargetID != 0) {
            Log(Area::Combat, "Released %s. No eligible target remains.", g_lastTargetName);
            // Entry vanished before hpPct==0 was seen â€” use saved position
            if (!s_seenLastTick.count(g_lastTargetID) && g_looterEnabled && g_lastTargetName[0] && g_lastTargetSavedX != 0)
                QueueCorpse(g_lastTargetID, g_lastTargetName, g_lastTargetSavedX, g_lastTargetSavedY, g_lastTargetSavedZ, true);
            *(DWORD*)ADDR_ATTACK_ID = 0;
            AttackInternal(0);
            g_lastTargetID = 0;
            g_lastTargetName[0] = 0;
        }
        g_inCombat = false;
        return;
    }

    // Sort: priority ASC (1=most important), then distance ASC within same priority tier
    std::stable_sort(cands.begin(), cands.end(), [training,clearingForLogout](const Cand& a, const Cand& b) {
        if (clearingForLogout) return a.hp<b.hp;
        if (training) {
            if ((a.dist<=1)!=(b.dist<=1)) return a.dist<=1;
            if ((a.hp>20)!=(b.hp>20)) return a.hp>20;
            if (a.hp>20 && a.hp!=b.hp) return a.hp>b.hp;
        }
        if (a.priority != b.priority) return a.priority < b.priority;
        return a.dist < b.dist;
        });

    // Sticky targeting: keep current target unless a strictly more-important (lower number) priority appears.
    // Within the same priority tier, we never switch away from the current target â€” kill it first.
    int chosen = 0; // default: best candidate (highest priority, closest within that tier)
    if (g_lastTargetID != 0) {
        for (int i = 0; i < (int)cands.size(); i++) {
            if (cands[i].id == g_lastTargetID) {
                if ((training && !clearingForLogout && ((cands[i].dist>1 && cands[0].dist<=1) || (cands[i].hp<=20 && cands[0].hp>20 && (cands[0].dist<=1 || cands[i].dist>1)))) ||
                    (!training && cands[0].priority < cands[i].priority)) {
                    // A genuinely more important target appeared â€” override
                    const char* reason = !training ? "higher list priority" : cands[i].dist > 1 && cands[0].dist <= 1 ?
                        "training target in melee range" : "health of the training targets";
                    Log(Area::Combat, "Switching from %s to %s (%s).", cands[i].name, cands[0].name, reason);
                    // chosen stays 0
                }
                else {
                    chosen = i; // same or lower importance â€” keep current target
                }
                break;
            }
        }
        // If g_lastTargetID not found in cands it died/vanished; chosen stays 0 (pick best)
    }

    DWORD targetId = cands[chosen].id;

    if (cands[chosen].reachable) {
        confirmedTarget=targetId;
        confirmedOwner=localId;
        confirmedAt=now;
    }
    bool newTarget = (targetId != g_lastTargetID);
    if (newTarget) {
        std::lock_guard<std::mutex> lock(markerCorrectionMutex);
        if (targetId==markedSlimeId.load()) return;
        *(DWORD*)ADDR_ATTACK_ID = targetId;
        AttackInternal(targetId);
        g_lastTargetID = targetId;
        Log(Area::Combat, "Requested attack on %s (priority %d, distance %d).",
            cands[chosen].name, cands[chosen].priority, cands[chosen].dist);
    }
    strncpy_s(g_lastTargetName, cands[chosen].name, 32);
    g_lastTargetSavedX = cands[chosen].x;
    g_lastTargetSavedY = cands[chosen].y;
    g_lastTargetSavedZ = cands[chosen].z;
    g_inCombat = true;
    g_lastAttack = now;
}

static bool CorpseOnTile(DWORD id, int x, int y, int z);
static void QueueCorpse(DWORD creature, const char* name, int x, int y, int z, bool verifyTile) {
    std::lock_guard<std::mutex> lk(g_corpseMtx);
    if (!g_looterEnabled) return;
    const DWORD owner = GetLocalPlayerId();
    if (!owner) return;
    // Two creatures may die on the same tile.
    for (auto& e : g_corpseQueue)
        if (e.owner == owner && e.creature == creature) return;
    PendingCorpse p{};
    p.owner = owner;
    p.creature = creature;
    strncpy_s(p.name, name, 32);
    p.x = x; p.y = y; p.z = z;
    p.queuedAt = GetTickCount64();
    // Look up known corpse item ID from the user-configured table
    for (auto& ce : g_corpseTable)
        if (_stricmp(ce.name, name) == 0) { p.knownCorpseId = ce.corpseId; break; }
    if (!p.knownCorpseId || (verifyTile && !CorpseOnTile(p.knownCorpseId,x,y,z))) return;
    g_corpseQueue.push_back(p);
    Log(Area::Looter, Severity::Detail, "Corpse queued: %s at %d,%d,%d%s", name, x, y, z,
        p.knownCorpseId ? "" : " (ID unknown)");
}

static DWORD GetTileTopItemId(int, int) { return 0; }

// Saves a newly learned corpse ID to both g_corpseTable and monsterid.ini.
static void LearnCorpseId(const char* name, DWORD id) {
    // Update in-memory table
    bool tableUpdated = false;
    for (auto& e : g_corpseTable)
        if (_stricmp(e.name, name) == 0) { e.corpseId = id; tableUpdated = true; break; }
    if (!tableUpdated) {
        CorpseEntry e{}; e.corpseId = id; strncpy_s(e.name, name, 63); g_corpseTable.push_back(e);
    }
    // Append/update monsterid.ini â€” read existing, replace or append line
    std::string iniPath = g_dllDir + "monsterid.ini";
    std::vector<std::string> lines;
    bool found = false;
    {
        std::ifstream fin(iniPath);
        std::string ln;
        while (std::getline(fin, ln)) {
            size_t eq = ln.find('=');
            if (eq != std::string::npos) {
                std::string key = ln.substr(0, eq);
                while (!key.empty() && key.back() == ' ') key.pop_back();
                if (_stricmp(key.c_str(), name) == 0) {
                    char buf[128]; snprintf(buf, sizeof(buf), "%s = %u", name, id);
                    lines.push_back(buf); found = true; continue;
                }
            }
            lines.push_back(ln);
        }
    }
    {
        std::ofstream fout(iniPath);
        for (auto& l : lines) fout << l << "\n";
        if (!found) {
            char buf[128]; snprintf(buf, sizeof(buf), "%s = %u", name, id);
            fout << buf << "\n";
        }
        fout.close();
        if (!fout) {
            Log(Area::Looter, Severity::Warning, "Learned %s for this session. Could not save the corpse list.", name);
            return;
        }
    }
    Log(Area::Looter, "Learned corpse ID: %s = %u  (saved to monsterid.ini)", name, id);
}

// Scans the entire battlelist for dead creatures near the player and queues their corpses.
// Runs every tick so it works regardless of whether auto-attack was targeting the creature.
// Watches for the aliveâ†’dead hp transition in the battlelist.
// Only creatures that die while visible are queued â€” old corpses already at hp=0
// when first seen are ignored, which prevents re-queuing area corpses on every pass.
// Works for both bot kills (auto-attack) and manual player kills.
static SessionSheet sessionSheet;
static std::mutex sessionSheetMutex;
static DWORD sessionPlayer;
static std::atomic<bool> characterOnline{false};
static void NotifyCharacterEvent(DiscordAlarm kind, const std::string& message, std::string subject = {});

static void NotifyProgress(const SessionProgress& previous, const SessionProgress& current) {
    if (current.levels[8] > previous.levels[8])
        NotifyCharacterEvent(DiscordAlarm::LevelGain, "Character advanced to level " + std::to_string(current.levels[8]) + ".");
    for (int i = 0; i < 8; ++i) {
        if (current.levels[i] > previous.levels[i])
            NotifyCharacterEvent(DiscordAlarm::SkillGain, std::string(goalSkillNames[i]) + " advanced to " + std::to_string(current.levels[i]) + ".");
    }
}

static bool sampleSession() {
    const DWORD player=GetLocalPlayerId();
    if (!player || MemDW(Tibia772::ConnectionStatus)!=8) { sessionPlayer=0; return false; }
    SessionProgress progress;
    if (!MemR(ADDR_XP,&progress.xp,4)) return false;
    for (int i=0;i<9;++i) {
        const auto level=i<7 ? Tibia772::SkillLevels+i*4 : i==7 ? ADDR_MAGIC_LVL : Tibia772::Level;
        const auto pct=i<7 ? Tibia772::SkillPercents+i*4 : i==7 ? Tibia772::MagicLevelPercent : Tibia772::LevelPercent;
        if (!MemR(level,&progress.levels[i],4) || !MemR(pct,&progress.percents[i],4) ||
            progress.levels[i]<0 || progress.percents[i]<0 || progress.percents[i]>100) return false;
    }
    if (!progress.levels[8] || GetLocalPlayerId()!=player) return false;
    std::lock_guard<std::mutex> lock(sessionSheetMutex);
    if (sessionSheet.player == player && sessionSheet.current.levels[8] != progress.levels[8]) {
        Log(Area::Session, "Level changed from %d to %d.", sessionSheet.current.levels[8], progress.levels[8]);
    }
    if (sessionSheet.player == player) {
        for (int i = 0; i < 8; ++i) {
            if (sessionSheet.current.levels[i] != progress.levels[i])
                Log(Area::Session, "%s changed from %d to %d.", goalSkillNames[i], sessionSheet.current.levels[i], progress.levels[i]);
        }
    }
    if (sessionPlayer == player && sessionSheet.player == player)
        NotifyProgress(sessionSheet.current, progress);
    sessionPlayer=player;
    sessionSheet.Sample(player, progress);
    return true;
}
static void TickScanDeadCreatures() {
    static std::map<DWORD,BYTE> s_lastHpPct;
    static DWORD previousTarget=0, previousPlayer=0;
    if (!sessionPlayer || previousPlayer!=sessionPlayer) {
        s_lastHpPct.clear(); previousTarget=0; previousPlayer=sessionPlayer;
    }
    if (!sessionPlayer && !g_looterEnabled) return;
    const DWORD currentTarget=MemDW(ADDR_ATTACK_ID);
    const int px=MemInt(ADDR_PLAYER_X), py=MemInt(ADDR_PLAYER_Y), pz=MemInt(ADDR_PLAYER_Z);
    if (px<100) return;
    std::map<DWORD,BYTE> observed;
    for (int i = 0; i < MAX_SLOTS; i++) {
        Creature c;
        if (!ReadCreature(i, c)) continue;
        if (c.name[0] == '\0') continue;
        if (c.z != pz) continue;

        BYTE prev = 255;
        auto it = s_lastHpPct.find(c.id);
        if (it != s_lastHpPct.end()) prev = it->second;
        observed[c.id] = c.hpPct;

        // Queue only on the aliveâ†’dead transition, never for pre-existing corpses
        if (prev == 0 || prev == 255) continue; // was already dead, or never seen
        if (c.hpPct != 0) continue;             // still alive

        int dist = std::max(abs(c.x - px), abs(c.y - py));
        if (dist > 10) continue;

        if (sessionPlayer && c.id!=sessionPlayer && (c.id==currentTarget || c.id==previousTarget)) {
            {
                std::lock_guard<std::mutex> lock(sessionSheetMutex);
                sessionSheet.RecordKill(c.name);
            }
            Log(Area::Combat, "Target died: %s.", c.name);
        }
        if (g_looterEnabled) QueueCorpse(c.id, c.name, c.x, c.y, c.z);
    }
    previousTarget=currentTarget;
    s_lastHpPct.swap(observed);
}

static ULONGLONG walkerLootUntil=0;
static std::array<DWORD,CONTAINER_COUNT> openedCorpseTypes{};
// Use the same queued body for opening and movement until it finishes or times out.
static auto NextCorpse(DWORD owner, int px, int py, int pz, ULONGLONG now) {
    auto first = g_corpseQueue.end();
    for (auto it = g_corpseQueue.begin(); it != g_corpseQueue.end(); ++it) {
        if (it->owner != owner || !it->knownCorpseId || it->z != pz) continue;
        if (it->started && now-it->started < 20000) return it;
        if (!it->started && now-it->queuedAt < 120000 && abs(it->x-px) <= 7 && abs(it->y-py) <= 5 && first == g_corpseQueue.end())
            first = it;
    }
    return first;
}
static int OpenRange(const PendingCorpse& body) { return body.attempts ? 1 : LOOT_OPEN_RANGE; }

static void TickCorpse() {
    std::lock_guard lock(g_corpseMtx);
    if (!g_looterEnabled || !sessionPlayer) {
        g_corpseQueue.clear();
        openedCorpseTypes.fill(0);
        walkerLootUntil = 0;
        return;
    }
    const auto now = GetTickCount64();
    std::erase_if(g_corpseQueue, [&](const PendingCorpse& body) {
        const bool expired = body.started ? now-body.started >= 20000 : now-body.queuedAt >= 120000;
        if (expired && body.owner == sessionPlayer) Log(Area::Looter, "Stopped waiting for the corpse of %s.", body.name);
        return body.owner != sessionPlayer || expired;
    });
    const int px=MemInt(ADDR_PLAYER_X), py=MemInt(ADDR_PLAYER_Y), pz=MemInt(ADDR_PLAYER_Z);
    auto it = NextCorpse(sessionPlayer, px, py, pz, now);
    if (it == g_corpseQueue.end()) return;
    if (!it->started) it->started = now;
    if (it->openingCI >= 0) {
        const BYTE* record = g_ContainerCache + it->openingCI * CONTAINER_SIZE;
        if (ContainerSlotActive(record) && ContainerType(record) == it->knownCorpseId) {
            openedCorpseTypes[it->openingCI] = it->knownCorpseId;
            g_containerOpenedAt[it->openingCI] = now;
            walkerLootUntil = now + CORPSE_LOAD_WAIT_MS + GLOBAL_COOLDOWN_MS;
            Log(Area::Looter, Severity::Detail, "Confirmed open corpse of %s.", it->name);
            g_corpseQueue.erase(it);
            return;
        }
        if (now-it->sent < 3000) return;
        it->openingCI = -1;
        if (it->attempts >= 3) {
            Log(Area::Looter, Severity::Warning, "Could not confirm opening the corpse of %s after three attempts.", it->name);
            g_corpseQueue.erase(it);
            return;
        }
    }
    if (now < walkerLootUntil || now-it->queuedAt < 1000 || now-g_lastWalkTime < 300 ||
        now-g_lastServerAction < GLOBAL_COOLDOWN_MS ||
        std::max(abs(it->x-px),abs(it->y-py)) > OpenRange(*it)) return;
    for (int ci=0; ci<CONTAINER_COUNT; ++ci) {
        if (ContainerSlotActive(g_ContainerCache + ci*CONTAINER_SIZE)) continue;
        it->openingCI = ci;
        it->sent = now;
        ++it->attempts;
        TibiaPos pos = { (WORD)it->x, (WORD)it->y, (BYTE)it->z };
        UseItemDirect(pos, (WORD)it->knownCorpseId, 0, (BYTE)ci);
        g_lastServerAction = now;
        Log(Area::Looter, "Requested to open the corpse of %s (attempt %d).", it->name, it->attempts);
        return;
    }
    // Reclaim a finished corpse only when every container window is occupied.
    std::lock_guard lootLock(g_lootMtx);
    for (int ci=0; ci<CONTAINER_COUNT; ++ci) {
        const BYTE* record = g_ContainerCache + ci*CONTAINER_SIZE;
        if (!openedCorpseTypes[ci] || ContainerType(record) != openedCorpseTypes[ci] ||
            ci == g_mainContainerCI || ci == g_goldContainerCI || now-g_containerOpenedAt[ci] < CORPSE_LOAD_WAIT_MS) continue;
        DWORD count = *reinterpret_cast<const DWORD*>(record + 56);
        if (count > 36) continue;
        bool wanted = false;
        for (DWORD slot=0; slot<count && !wanted; ++slot) {
            const DWORD id = *reinterpret_cast<const DWORD*>(record + 60 + slot*12);
            wanted = std::any_of(g_customLootList.begin(), g_customLootList.end(), [id](const LootItem& item){ return item.id == id; });
        }
        if (wanted) continue;
        CloseContainerDirect(ci);
        g_lastServerAction = now;
        return;
    }
}

// Returns the best destination CI for non-gold loot (main BP or a chained inner bag).
// goldCI is explicitly excluded so gold BP is never used as the main loot destination.
static int FindActiveLootCI(int mainCI, int goldCI) {
    if (mainCI >= 0) {
        BYTE* buf = g_ContainerCache + mainCI * CONTAINER_SIZE;
        if (ContainerSlotActive(buf) && *(DWORD*)(buf + 56) < static_cast<DWORD>(BagCapacity(buf))) return mainCI;
    }
    for (int ci = 0; ci < CONTAINER_COUNT; ci++) {
        if (ci == mainCI || ci == goldCI) continue; // never use the gold BP as main loot dest
        BYTE* buf = g_ContainerCache + ci * CONTAINER_SIZE;
        if (!ContainerSlotActive(buf)) continue;
        DWORD type = ContainerType(buf);
        if (type != g_mainBpItemId) continue;
        if (*(DWORD*)(buf + 56) < static_cast<DWORD>(BagCapacity(buf))) return ci;
    }
    return mainCI;
}

struct ContainerChain {
    int ci = -1;
    DWORD child = 0;
    ULONGLONG sent = 0;
    BYTE before[CONTAINER_SIZE]{};
};
static ContainerChain mainChain, goldChain;
static std::atomic<DWORD> mainChainType{0}, goldChainType{0};
static DWORD MainType() { const DWORD child = mainChainType.load(); return child ? child : g_mainBpItemId.load(); }
static DWORD GoldType() { const DWORD child = goldChainType.load(); return child ? child : g_goldBpItemId.load(); }

static bool ChainPending(ContainerChain& chain, std::atomic<DWORD>& activeType,
                         std::atomic<int>& assignedCI, ULONGLONG now) {
    if (chain.ci < 0) return false;
    const BYTE* record = g_ContainerCache + chain.ci * CONTAINER_SIZE;
    if (MatchesBackpack(chain.ci, chain.child) && memcmp(record, chain.before, CONTAINER_SIZE) != 0) {
        activeType = chain.child;
        assignedCI = chain.ci;
    } else if (now - chain.sent < 1800) return true;
    chain = {};
    return false;
}

static bool OpenNestedContainer(int ci, bool gold, ULONGLONG now) {
    const BYTE* record = g_ContainerCache + ci * CONTAINER_SIZE;
    const DWORD count = *reinterpret_cast<const DWORD*>(record + 56);
    if (count < static_cast<DWORD>(BagCapacity(record))) return false;
    for (DWORD slot = 0; slot < std::min(count, 36UL); ++slot) {
        const DWORD type = *reinterpret_cast<const DWORD*>(record + 60 + slot * 12);
        if (!BackpackType(type)) continue;
        if (!gold && g_goldContainerCI < 0 && type == g_goldBpItemId && type != g_mainBpItemId) continue;
        auto& pending = gold ? goldChain : mainChain;
        pending.ci = ci;
        pending.child = type;
        pending.sent = now;
        memcpy(pending.before, record, CONTAINER_SIZE);
        UseItemDirect(ContainerPos(ci, slot), static_cast<WORD>(type), static_cast<BYTE>(slot), static_cast<BYTE>(ci));
        g_lastServerAction = now;
        Log(Area::Looter, "Requested nested %s for %s loot.", BackpackLabel(type).c_str(), gold ? "gold" : "main");
        return true;
    }
    return false;
}
// ======================= BOT TICK: LOOTER INIT =======================
// Scans the container cache each tick and assigns CIs as soon as the right containers are open.
static ULONGLONG g_lastAutoOpenMainMs = 0;
static ULONGLONG g_lastAutoOpenGoldMs = 0;
static const int AUTO_OPEN_COOLDOWN_MS = 2000; // wait between consecutive auto-open attempts

static void TickLooterInit() {
    if (!g_looterEnabled) {
        mainChain={}; mainChainType=0;
        goldChain={}; goldChainType=0;
        g_mainContainerCI = -1;
        g_goldContainerCI = -1;
        return;
    }

    ULONGLONG now = GetTickCount64();

    if (ChainPending(mainChain, mainChainType, g_mainContainerCI, now) ||
        ChainPending(goldChain, goldChainType, g_goldContainerCI, now)) return;
    if (mainChainType && !MatchesBackpack(g_mainContainerCI, mainChainType)) mainChainType=0;
    if (goldChainType && !MatchesBackpack(g_goldContainerCI, goldChainType)) goldChainType=0;
    // ---- Main BP ----
    int mainCI = (int)g_mainContainerCI;
    bool mainOpen = MatchesBackpack(mainCI, MainType());
    if (!mainOpen) {
        // Search all open containers for the configured main BP type
        int found = FindContainerCI(-1, g_mainBpItemId,g_goldContainerCI);
        if (found >= 0) {
            g_mainContainerCI = mainCI = found;
            Log(Area::Looter, Severity::Detail, "Main BP detected at CI=%d  type=%u  name='%.32s'",
                found,
                *(DWORD*)(g_ContainerCache + found * CONTAINER_SIZE + 4),
                (char*)(g_ContainerCache + found * CONTAINER_SIZE + 16));
        }
        else {
            // Not open â€” auto-open the equipped backpack slot
            DWORD equipId = MemDW(ADDR_EQUIP_BACKPACK);
            const DWORD configured = g_mainBpItemId.load();
            const bool learnEquipped = configured == ITEM_BAG || configured == ITEM_BACKPACK;
            if (equipId && (equipId == configured || learnEquipped) && now - g_lastAutoOpenMainMs > AUTO_OPEN_COOLDOWN_MS) {
                int freeCI = 0;
                while (freeCI < CONTAINER_COUNT &&
                       ContainerSlotActive(g_ContainerCache + freeCI * CONTAINER_SIZE)) ++freeCI;
                if (freeCI == CONTAINER_COUNT) return;
                g_lastAutoOpenMainMs = now;
                // Learn type so detection works regardless of current combo setting
                g_mainBpItemId = equipId;
                TibiaPos equipPos = { 0xFFFF, 0x0003, 0x00 };
                UseItemDirect(equipPos, (WORD)equipId, 0, (BYTE)freeCI);
                Log(Area::Looter, Severity::Detail, "Auto-opening equipped BP (type=%u) into CI=%d", equipId, freeCI);
            }
            mainCI = -1;
        }
    }

    if (mainCI < 0) return;

    // ---- Gold BP ----
    int goldCI = (int)g_goldContainerCI;
    bool goldOpen = (goldCI != mainCI && MatchesBackpack(goldCI, GoldType()));
    if (!goldOpen) {
        // Search all open containers (excluding main) for the gold BP type
        int found = FindContainerCI(-1, g_goldBpItemId, mainCI);
        if (found >= 0) {
            g_goldContainerCI = found;
            Log(Area::Looter, Severity::Detail, "Gold BP detected at CI=%d  type=%u  name='%.32s'",
                found,
                *(DWORD*)(g_ContainerCache + found * CONTAINER_SIZE + 4),
                (char*)(g_ContainerCache + found * CONTAINER_SIZE + 16));
        }
        else if (now - g_lastAutoOpenGoldMs > AUTO_OPEN_COOLDOWN_MS) {
            // Gold BP not open â€” scan main BP slots for any bag/backpack that isn't main type
            BYTE* mainBuf = g_ContainerCache + mainCI * CONTAINER_SIZE;
            DWORD itemCount = *(DWORD*)(mainBuf + 56);
            DWORD goldType = (DWORD)g_goldBpItemId;

            for (int slot = 0; slot < (int)itemCount && slot < 36; slot++) {
                DWORD slotType = *(DWORD*)(mainBuf + 60 + slot * 12);
                if (goldType ? slotType != goldType : (!BackpackType(slotType) || slotType == g_mainBpItemId)) continue;

                int freeCI = -1;
                for (int ci = 0; ci < CONTAINER_COUNT; ci++) {
                    if (ci == mainCI) continue;
                    if (!ContainerSlotActive(g_ContainerCache + ci * CONTAINER_SIZE)) { freeCI = ci; break; }
                }
                if (freeCI < 0) break; // no free slot this tick

                g_lastAutoOpenGoldMs = now;
                g_goldBpItemId = slotType; // learn actual type for future detection
                g_goldContainerCI = freeCI;   // pre-assign so TickLoot knows before cache updates
                TibiaPos goldPos = ContainerPos(mainCI, slot);
                UseItemDirect(goldPos, (WORD)slotType, (BYTE)slot, (BYTE)freeCI);
                Log(Area::Looter, Severity::Detail, "Auto-opening gold BP (type=%u, slot=%d) into CI=%d", slotType, slot, freeCI);
                break;
            }
        }
    }
}

// ======================= BOT TICK: LOOT =======================
// Drags items from corpse containers to the appropriate backpack.
// Gold always goes to the gold backpack. All moves use MoveItemDirect (in-process, no mouse).
// Other items go to the main backpack.
// Per-container timing: each corpse gets a 400ms grace period after opening before we loot it.
static bool IsLootStackable(DWORD id);
struct LootReceipt {
    DWORD player=0,item=0,fromType=0,toType=0;
    int from=0,to=0,beforeFrom=0,beforeTo=0,requested=0;
    ULONGLONG sent=0;
};
static LootReceipt receipt;
static int LootQuantity(const BYTE* record,DWORD id) {
    int total=0;
    const DWORD count=*reinterpret_cast<const DWORD*>(record+56);
    const bool stack=IsLootStackable(id);
    for (DWORD i=0;i<std::min(count,36UL);++i) {
        const auto* slot=reinterpret_cast<const DWORD*>(record+60+12*i);
        if (slot[0]==id) total+=stack ? std::clamp(slot[1],1UL,100UL) : 1;
    }
    return total;
}
static std::string LootLabel(DWORD id);
static bool AwaitLootReceipt(ULONGLONG now) {
    if (!receipt.item) return false;
    const BYTE* from=g_ContainerCache+receipt.from*CONTAINER_SIZE;
    const BYTE* to=g_ContainerCache+receipt.to*CONTAINER_SIZE;
    if (receipt.player==sessionPlayer && ContainerSlotActive(from) && ContainerSlotActive(to) &&
        *reinterpret_cast<const DWORD*>(from+4)==receipt.fromType &&
        *reinterpret_cast<const DWORD*>(to+4)==receipt.toType) {
        const int moved=std::min({receipt.beforeFrom-LootQuantity(from,receipt.item),
                                  LootQuantity(to,receipt.item)-receipt.beforeTo,receipt.requested});
        if (moved>0) {
            {
                std::lock_guard<std::mutex> lock(sessionSheetMutex);
                sessionSheet.RecordLoot(receipt.item, moved);
            }
            g_lastLoot=now;
            if (moved == receipt.requested)
                Log(Area::Looter, "Collected %d x %s.", moved, LootLabel(receipt.item).c_str());
            else
                Log(Area::Looter, "Confirmed %d of %d requested %s.", moved, receipt.requested, LootLabel(receipt.item).c_str());
        } else if (now-receipt.sent<2000) return true;
        else {
            static ULONGLONG nextTimeoutNotice = 0;
            if (now >= nextTimeoutNotice) {
                Log(Area::Looter, Severity::Warning, "Could not confirm collection of %s within two seconds. Session total unchanged.", LootLabel(receipt.item).c_str());
                nextTimeoutNotice = now + 30000;
            }
        }
    } else {
        Log(Area::Looter, Severity::Detail, "The character or container changed before collection could be confirmed.");
    }
    receipt={};
    return false;
}
static int mealContainer=-1;
static DWORD mealItem=0;
static void TickLoot() {
    if (AwaitLootReceipt(GetTickCount64())) return;
    if (!g_looterEnabled) return;

    ULONGLONG now = GetTickCount64();

    // Update per-container open timestamps
    for (int ci = 0; ci < CONTAINER_COUNT; ci++) {
        BYTE* buf = g_ContainerCache + (ci * CONTAINER_SIZE);
        bool isOpen = ContainerSlotActive(buf);
        if (!isOpen || openedCorpseTypes[ci] != ContainerType(buf)) openedCorpseTypes[ci] = 0;
        if (isOpen && !g_containerWasOpen[ci])
            g_containerOpenedAt[ci] = now;
        g_containerWasOpen[ci] = isOpen;
    }

    if (now - g_lastServerAction < GLOBAL_COOLDOWN_MS) return;
    if (now - g_lastWalkTime < WALK_QUIET_MS)       return; // don't loot mid-step

    if (ChainPending(mainChain, mainChainType, g_mainContainerCI, now) ||
        ChainPending(goldChain, goldChainType, g_goldContainerCI, now)) return;
    int mainCI = FindContainerCI(g_mainContainerCI, MainType(),g_goldContainerCI);
    int goldCI = FindContainerCI(g_goldContainerCI, GoldType(), mainCI);
    int activeMainCI = FindActiveLootCI(mainCI, goldCI);

    for (int ci = 0; ci < CONTAINER_COUNT; ci++) {
        BYTE* buf = g_ContainerCache + (ci * CONTAINER_SIZE);
        if (!ContainerSlotActive(buf)) continue;
        if (ci == activeMainCI || ci == mainCI || ci == goldCI) continue;

        // Skip our own backpack types â€” they're BPs or chained inner bags, not corpses
        DWORD containerType = *(DWORD*)(buf + 4);
        if (containerType == (DWORD)g_mainBpItemId ||
            containerType == (DWORD)g_goldBpItemId ||
            BackpackType(ContainerType(buf))) continue;

        DWORD itemCount = *(DWORD*)(buf + 56);
        // If items haven't arrived yet, respect the wait. If they have, proceed immediately.
        if (itemCount == 0 && now - g_containerOpenedAt[ci] < (ULONGLONG)CORPSE_LOAD_WAIT_MS) continue;
        if (itemCount == 0) {
            // Corpse is empty â€” close it to free up the CI slot
            CloseContainerDirect(ci);
            continue;
        }

        // Scan each slot; skip non-lootable items instead of abandoning the whole container
        for (int slot = 0; slot < (int)itemCount && slot < 36; slot++) {
            DWORD itemId = *(DWORD*)(buf + 60 + slot * 12);
            DWORD stackCnt = *(DWORD*)(buf + 60 + slot * 12 + 4);
            if (itemId == 0 || (ci==mealContainer && itemId==mealItem)) continue;

            bool goldItem = IsGold(itemId);

            {
                std::lock_guard<std::mutex> lk(g_lootMtx);
                if (std::none_of(g_customLootList.begin(),g_customLootList.end(),
                    [itemId](const LootItem& item){ return item.id==itemId; })) continue;
            }

            // Capacity gate for non-gold items
            if (g_capLimitEnabled && !goldItem) {
                DWORD cap = MemDW(ADDR_CAPACITY);
                if ((int)cap < g_minCapThreshold) {
                    static ULONGLONG nextCapacityNotice = 0;
                    if (now >= nextCapacityNotice) {
                        Log(Area::Looter, "Skipping non-gold loot at %lu capacity (minimum %d).", cap, g_minCapThreshold.load());
                        nextCapacityNotice = now + 60000;
                    }
                    continue;
                }
            }

            int destCI = goldItem ? goldCI : activeMainCI;
            if (destCI < 0) continue;

            // Merge coins into a partial stack before opening another container.
            // Scan destination for a slot with the same item type and room left (< 100).
            // For non-gold: append to the end as before.
            BYTE* destBuf = g_ContainerCache + destCI * CONTAINER_SIZE;
            DWORD destItemCount = *(DWORD*)(destBuf + 56);
            int   destSlot = (int)destItemCount; // default: append
            if (goldItem) {
                for (int ds = 0; ds < (int)destItemCount && ds < 36; ds++) {
                    DWORD dsType = *(DWORD*)(destBuf + 60 + ds * 12);
                    DWORD dsCnt = *(DWORD*)(destBuf + 60 + ds * 12 + 4);
                    if (dsType == itemId && dsCnt < 100) {
                        destSlot=ds; stackCnt=std::min(stackCnt,100UL-dsCnt); break;
                    }
                }
            }
            if (destSlot==static_cast<int>(destItemCount) && destSlot>=BagCapacity(destBuf)) {
                if (OpenNestedContainer(destCI,goldItem,now)) return;
                continue;
            }
            TibiaPos fromPos = ContainerPos(ci, slot);
            TibiaPos toPos = ContainerPos(destCI, destSlot);
            Log(Area::Looter, Severity::Detail, "Requested move of item %u x%u from container %d slot %d to container %d (gold %d, main %d).",
                itemId, stackCnt, ci, slot, destCI, goldCI, activeMainCI);
            const int quantity=IsLootStackable(itemId) ? std::clamp(stackCnt,1UL,100UL) : 1;
            if (sessionPlayer) {
                receipt={sessionPlayer,itemId,containerType,*reinterpret_cast<const DWORD*>(destBuf+4),
                         ci,destCI,LootQuantity(buf,itemId),LootQuantity(destBuf,itemId),quantity,now};
            }
            walkerLootUntil=now+CORPSE_LOAD_WAIT_MS+GLOBAL_COOLDOWN_MS;
            MoveItemDirect(fromPos,toPos,static_cast<WORD>(itemId),static_cast<BYTE>(slot),static_cast<BYTE>(quantity));
            g_lastServerAction=GetTickCount64();
            return; // one action per tick; next tick picks up where we left off
        }
    }
}

// ======================= BOT TICK: EAT =======================
// Infer a meal only when one visible container loses exactly one edible unit
// and every other visible slot still matches. A drop out of view is ambiguous.
struct FoodChange { int container=-1; DWORD item=0; };
static FoodChange SingleFoodLoss(const BYTE* before, const BYTE* after) {
    FoodChange change;
    for (int ci=0; ci<CONTAINER_COUNT; ++ci) {
        const BYTE* a=before+ci*CONTAINER_SIZE;
        const BYTE* b=after+ci*CONTAINER_SIZE;
        if (memcmp(a,b,56)!=0) return {}; // Opened, closed or replaced container.
        if (!ContainerSlotActive(a)) continue;
        const DWORD na=*reinterpret_cast<const DWORD*>(a+56), nb=*reinterpret_cast<const DWORD*>(b+56);
        if (na>36 || nb>na || na-nb>1) return {};
        a+=60; b+=60;
        DWORD i=0;
        while (i<nb && memcmp(a+i*12,b+i*12,12)==0) ++i;
        if (i==na) continue;
        const auto* oldSlot=reinterpret_cast<const DWORD*>(a+i*12);
        if (change.item || FoodSeconds(oldSlot[0])<=0) return {};
        const bool removed=na!=nb;
        if (removed) {
            if (IsLootStackable(oldSlot[0]) && oldSlot[1]>1) return {};
        } else {
            const auto* newSlot=reinterpret_cast<const DWORD*>(b+i*12);
            if (!IsLootStackable(oldSlot[0]) || newSlot[0]!=oldSlot[0] || oldSlot[1]<2 ||
                oldSlot[1]>100 || newSlot[1]!=oldSlot[1]-1 || newSlot[2]!=oldSlot[2]) return {};
        }
        const DWORD tail=removed ? i : i+1;
        if (memcmp(a+(i+1)*12,b+tail*12,(nb-tail)*12)!=0) return {};
        change={ci,oldSlot[0]};
    }
    return change;
}

static void CreditMeal(DWORD item,bool inferred) {
    const int seconds=FoodSeconds(item);
    g_trackedFood=std::min(FOOD_MAX_TICKS,g_trackedFood.load()+seconds);
    g_hungerSessionFed+=seconds;
    Log(Area::Utilities, inferred ? "Estimated manual meal: %s (+%d s)." : "Recorded meal: %s (+%d s).",FoodName(item),seconds);
}

static void TickEat() {
    struct Meal { int ci=-1; DWORD player=0,type=0,item=0; int quantity=0; ULONGLONG at=0; };
    static Meal pending;
    static DWORD owner=0;
    alignas(DWORD) static BYTE previous[sizeof(g_ContainerCache)];
    static bool havePrevious=false;
    const DWORD player=GetLocalPlayerId();
    if (owner!=player) {
        owner=player; pending={}; mealContainer=-1; mealItem=0; g_trackedFood=0; g_hungerSessionFed=0;
        havePrevious=false;
    }
    if (!player || !g_cacheValid) { havePrevious=false; return; }
    if (havePrevious && sessionPlayer==player) {
        const FoodChange loss=SingleFoodLoss(previous,g_ContainerCache);
        if (loss.item && !(loss.container==pending.ci && loss.item==pending.item) &&
            !(receipt.item==loss.item && receipt.from==loss.container))
            CreditMeal(loss.item,true);
    }
    memcpy(previous,g_ContainerCache,sizeof(previous));
    havePrevious=(sessionPlayer==player);
    const ULONGLONG now=GetTickCount64();
    auto quantity=[](const BYTE* record,DWORD item) {
        int sum=0;
        const DWORD count=std::min(36UL,*reinterpret_cast<const DWORD*>(record+56));
        for (DWORD i=0;i<count;++i) {
            const DWORD* slot=reinterpret_cast<const DWORD*>(record+60+i*12);
            if (slot[0]==item) sum+=std::clamp(slot[1],1UL,100UL);
        }
        return sum;
    };
    if (pending.ci>=0) {
        const BYTE* record=g_ContainerCache+pending.ci*CONTAINER_SIZE;
        if (ContainerSlotActive(record) && *reinterpret_cast<const DWORD*>(record+4)==pending.type) {
            if (quantity(record,pending.item)==pending.quantity-1) {
                CreditMeal(pending.item,false);
                pending={};
            } else if (now-pending.at<2000) return;
        }
        pending={};
    }
    mealContainer=-1; mealItem=0;
    if (!g_eat || now-g_lastEatServerAction<EAT_SERVER_COOLDOWN_MS ||
        now-g_lastServerAction<GLOBAL_COOLDOWN_MS) return;
    if (limitEatingByFood && g_trackedFood.load() >= g_eatThresholdPct.load()*FOOD_MAX_TICKS/100) return;

    // Rotate open containers so a backpack cannot monopolize attempts while a corpse is open.
    static int nextContainer=0;
    static std::array<unsigned,CONTAINER_COUNT> nextSlot{};
    for (int offset=0; offset<CONTAINER_COUNT; ++offset) {
        const int ci=(nextContainer+offset)%CONTAINER_COUNT;
        const BYTE* buf=g_ContainerCache+ci*CONTAINER_SIZE;
        if (!ContainerSlotActive(buf)) continue;
        const DWORD type=*reinterpret_cast<const DWORD*>(buf+4);
        const DWORD count=std::min(36UL,*reinterpret_cast<const DWORD*>(buf+56));
        for (DWORD i=0; i<count; ++i) {
            const DWORD slot=(nextSlot[ci]+i)%count;
            const DWORD itemId=*reinterpret_cast<const DWORD*>(buf+60+slot*12);
            if (FoodSeconds(itemId)<=0) continue;
            nextContainer=(ci+1)%CONTAINER_COUNT;
            nextSlot[ci]=slot+1;
            pending={ci,player,type,itemId,quantity(buf,itemId),now};
            mealContainer=ci; mealItem=itemId;
            UseItemDirect(ContainerPos(ci,static_cast<int>(slot)), static_cast<WORD>(itemId), static_cast<BYTE>(slot));
            g_lastEatServerAction=now;
            g_lastServerAction=now;            return;
        }
    }
}

// ======================= BOT TICK: MANA TRAINER =======================
static std::atomic<bool> maintainHaste{false}, curePoison{false};
static std::atomic<int> hasteChoice{0}, observedConditions{-1};
struct HasteSpell { const char* words; DWORD mana; int level; };
static constexpr HasteSpell hasteSpells[]={{"utani hur",60,14},{"utani gran hur",100,20}};
static constexpr int hasteIcon=64, poisonIcon=1;

static void TickConditionSpells(bool validCharacter) {
    const bool haste=maintainHaste.load(), cure=g_autoHeal.load() && curePoison.load();
    static DWORD owner=0;
    static ULONGLONG nextCure=0, nextHaste=0;
    if (!validCharacter || owner!=sessionPlayer) {
        nextCure=nextHaste=0;
        owner=validCharacter ? sessionPlayer : 0;
    }
    if ((!haste && !cure) || !validCharacter || !g_tibia) { observedConditions=-1; return; }
    const auto base=reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr));
    DWORD icons=0;
    if (!base || !MemR(base+(Tibia772::StatusIcons-Tibia772::PreferredImageBase),&icons,sizeof(icons))) {
        observedConditions=-1;
        return;
    }
    observedConditions=int(icons & (hasteIcon|poisonIcon));
    const auto now=GetTickCount64();
    if (now-g_lastServerAction<GLOBAL_COOLDOWN_MS || now-g_lastHeal<HEAL_COOLDOWN_MS) return;
    DWORD mana=0;
    if (!MemR(ADDR_MANA,&mana,sizeof(mana)) || !MemDW(ADDR_HP)) return;
    if (cure && (icons & poisonIcon) && mana>=30 && g_level>=10 && now>=nextCure) {
        CastSpell("exana pox");
        nextCure=now+5000;
        g_lastHeal=now;
        g_lastServerAction=now;
        Log(Area::Healer, "Requested exana pox for poison.");
        return;
    }
    const auto& spell=hasteSpells[hasteChoice.load()];
    if (haste && !(icons & hasteIcon) && mana>=spell.mana && g_level>=spell.level && now>=nextHaste) {
        CastSpell(spell.words);
        nextHaste=now+5000;
        g_lastServerAction=now;
        Log(Area::Utilities, "Requested %s.",spell.words);
    }
}

static void TickMana() {
    static DWORD owner = 0, lastMana = 0;
    static std::string lastSpell;
    static unsigned attempts = 0;
    if (!g_mana || !g_tibia || !sessionPlayer) { attempts = 0; return; }
    DWORD mana = 0, maximum = 0;
    if (!MemR(ADDR_MANA, &mana, sizeof(mana)) || !MemR(ADDR_MAX_MANA, &maximum, sizeof(maximum)) ||
        !maximum || mana > maximum) return;
    if (owner != sessionPlayer || lastMana != mana) attempts = 0;
    owner = sessionPlayer;
    lastMana = mana;

    const auto now = GetTickCount64();
    if (now - g_lastMana < MANA_CAST_COOLDOWN_MS || now - g_lastServerAction < GLOBAL_COOLDOWN_MS) return;
    const int cost = g_manaCost.load();
    const DWORD threshold = static_cast<DWORD>(uint64_t(maximum) * g_manaPct.load() / 100);
    if (cost < 0 || mana < threshold || mana < static_cast<DWORD>(cost)) return;
    std::string spell;
    {
        std::lock_guard lock(g_settingsMtx);
        spell = g_manaSpell;
    }
    if (spell != lastSpell) { lastSpell = spell; attempts = 0; }
    if (attempts >= 2 || !CastSpell(spell.c_str())) return;
    ++attempts;
    g_lastMana = g_lastServerAction = now;
    Log(Area::Utilities, "Requested '%s' (Mana: %lu/%lu).", spell.c_str(), mana, maximum);
    if (attempts == 2) Log(Area::Utilities, "Mana unchanged after previous request. Waiting for a mana change before another attempt.");
}

// ======================= BOT TICK: HEAL =======================
static bool UseHealingRune(HealAction action);
static void TickHeal() {
    if (!g_autoHeal || !g_tibia) return;
    const auto now=GetTickCount64();
    if (now-g_lastHeal<HEAL_COOLDOWN_MS || now-g_lastServerAction<GLOBAL_COOLDOWN_MS) return;
    const DWORD hp=MemDW(ADDR_HP), maxHP=MemDW(ADDR_MAX_HP), mana=MemDW(ADDR_MANA);
    if (!hp || !maxHP || hp>maxHP) return;

    std::vector<HealRule> rules;
    {
        std::lock_guard<std::mutex> lock(g_healMtx);
        rules=g_healRules;
    }
    if (rules.empty() && g_trainingMode) rules.push_back({"exura",60,OP_BELOW,MET_PERCENT,25});
    for (const auto& rule:rules) {
        const bool percent=rule.metric==MET_PERCENT;
        if (rule.value<0 || (percent && rule.value>100)) continue;
        const uint64_t actual=percent ? uint64_t(hp)*100 : hp;
        const uint64_t threshold=percent ? uint64_t(maxHP)*rule.value : rule.value;
        if (rule.op==OP_BELOW ? actual>threshold : actual<threshold) continue;
        const char* actionName=rule.spell;
        if (rule.action==HealAction::Spell) {
            if (!rule.spell[0] || rule.manaCost<0) continue;
            const int cost=_stricmp(rule.spell,"exura")==0 ? std::max(25,rule.manaCost) : rule.manaCost;
            if (mana<static_cast<DWORD>(cost)) continue;
            CastSpell(rule.spell);
        } else {
            if (!UseHealingRune(rule.action)) continue;
            actionName=healActions[static_cast<int>(rule.action)];
        }
        g_lastHeal=now;
        g_lastServerAction=now;
        Log(Area::Healer, "Requested %s at %u/%u HP.",actionName,hp,maxHP);
        return;
    }
}
// ======================= BOT TICK: ANTI-IDLE =======================
static void TickIdle() {
    static DWORD previousPlayer=0;
    static int x=0,y=0,z=-1;
    const DWORD player=GetLocalPlayerId();
    const int px=MemInt(ADDR_PLAYER_X),py=MemInt(ADDR_PLAYER_Y),pz=MemInt(ADDR_PLAYER_Z);
    if (previousPlayer!=player || pz!=z) g_observedFacing=-1;
    else if (px!=x || py!=y) {
        const int dx=px-x,dy=py-y;
        const int direction=dx==0 && dy==-1 ? 0 : dx==1 && dy==0 ? 1 :
                            dx==0 && dy==1 ? 2 : dx==-1 && dy==0 ? 3 : -1;
        g_observedFacing=direction;
    }
    static int restore=-1;
    static ULONGLONG restoreAt=0;
    static unsigned idleEpoch=0;
    const auto epoch = automationEpoch.load();
    if (idleEpoch != epoch) {
        idleEpoch = epoch;
        restore = -1;
        g_lastIdle = 0;
    }
    const bool moved=previousPlayer!=player || z!=pz || x!=px || y!=py;
    previousPlayer=player; x=px; y=py; z=pz;
    const auto now=GetTickCount64();
    if (restore>=0) {
        if (moved || g_observedFacing!=restore) restore=-1;
        else if (now>=restoreAt || !g_idle) {
            if (g_tibia && g_origTibiaWndProc) PostGameAction(WM_BOT_TURN,restore);
            restore=-1;
        }
    }
    if (!g_idle || !player) { g_lastIdle=0; return; }
    if (!g_lastIdle) { g_lastIdle=now; return; }
    const int original=g_observedFacing.load();
    if (now-g_lastIdle<IDLE_TIMEOUT_MS || original<0 || !g_tibia || !g_origTibiaWndProc ||
        now-g_lastWalkTime<1000) return;
    for (int key : {VK_CONTROL,VK_SHIFT,VK_MENU,VK_UP,VK_RIGHT,VK_DOWN,VK_LEFT})
        if (GetAsyncKeyState(key)&0x8000) return;
    static std::mt19937 rng{static_cast<unsigned>(GetTickCount64())};
    const int quarterTurn=std::uniform_int_distribution<int>(0,1)(rng) ? 1 : 3;
    if (PostGameAction(WM_BOT_TURN,(original+quarterTurn)%4)) {
        restore=original; restoreAt=now+350; g_lastIdle=now;
    }
}
// ======================= BOT TICK: LIGHT =======================
static void TickLight() {
    struct Override { DWORD owner=0; uintptr_t entry=0; BYTE natural[2]{}; bool applied[2]{}; };
    static Override state;
    const bool enabled=g_light.load();
    if (!enabled && !state.entry) return;
    const auto now=GetTickCount64();
    if (enabled && now-g_lastLight<50) return;
    g_lastLight=now;
    const DWORD id=GetLocalPlayerId();
    const DWORD forced[]={250,215};
    auto release=[&]() {
        if (state.entry && MemDW(state.entry-4)==state.owner) {
            for (int i=0;i<2;++i) {
                BYTE current=0;
                const auto address=state.entry+112+i*4;
                if (state.applied[i] && !MemR(address,&current,1)) continue;
                if (state.applied[i] && current==forced[i] &&
                    !MemW(address,&state.natural[i],1)) continue;
                state.applied[i]=false;
            }
            if (state.applied[0] || state.applied[1]) return;
        }
        state={};
    };
    if (!enabled || id!=state.owner || (state.entry && MemDW(state.entry-4)!=id)) release();
    if (!enabled || !id) return;
    if (!state.entry) {
        for (int i=0;i<MAX_SLOTS;++i) {
            const auto entry=BATTLELIST_START+static_cast<uintptr_t>(i)*BL_ENTRY_SIZE;
            if (MemDW(entry-4)==id) {state.entry=entry; state.owner=id; break;}
        }
    }
    if (!state.entry || state.owner!=id) return;
    for (int i=0;i<2;++i) {
        BYTE current=0;
        const auto address=state.entry+112+i*4;
        if (!MemR(address,&current,1) || current==forced[i]) continue;
        state.natural[i]=current;
        const BYTE value=static_cast<BYTE>(forced[i]);
        state.applied[i]=MemW(address,&value,1);
    }
}
// ======================= BOT TICK: STATS / XP TRACKING =======================
// Only the worker writes the sample window. Reset it when the character changes.
static void TickStats(bool sampled) {
    ULONGLONG now = GetTickCount64();

    static const ULONGLONG started = now;
    const ULONGLONG elapsed = now - started;
    static Knightmare::ExperienceRate xpRate;
    g_xpPerHour = xpRate.Update(now, sessionPlayer, sessionSheet.current.xp, sampled);

    g_level = sampled ? sessionSheet.current.levels[8] : MemInt(Tibia772::Level);
    g_levelPct = sampled ? sessionSheet.current.percents[8] : std::clamp(MemInt(Tibia772::LevelPercent),0,100);
    // Tracked food countdown â€” decrement by 1 every second
    if (g_lastFoodDecrement == 0) g_lastFoodDecrement = now;
    if (now - g_lastFoodDecrement >= 1000) {
        int cur = g_trackedFood.load();
        const auto seconds=(now-g_lastFoodDecrement)/1000;
        g_trackedFood=cur-static_cast<int>(std::min<ULONGLONG>(cur,seconds));
        g_lastFoodDecrement += seconds*1000; // drift-free: advance by exactly 1000ms each time
    }

    sessionSeconds.store(elapsed / 1000, std::memory_order_relaxed);
}

// ======================= BOT TICK: CAVEBOT WALKER =======================
static bool FindWaypointUseTarget(const Waypoint& wp, WORD& itemId, BYTE& stackPos, std::string& problem);
static std::atomic<bool> walkerPathAlarm{true};
static std::atomic<bool> disconnectAlarm{true};
enum AlarmChannel : unsigned { LocalChannel = 1, DiscordChannel = 2 };
static unsigned AlarmChannels(bool local, bool discord) { return (local ? LocalChannel : 0u) | (discord ? DiscordChannel : 0u); }
static void RingAlarm(unsigned channels, DiscordAlarm kind, const std::string& message, std::string subject = {}, DWORD character = 0);
using Knightmare::Routing::RouteStep;
static RouteStep StepToVisibleWaypoint(const Waypoint& wp, int px, int py);

struct WalkerPathNotice {
    using Destination = std::tuple<DWORD,int,int,int,int,WPType>;
    bool blocked = false;
    unsigned notified = 0;
    bool unavailable = false;
    Destination destination{};

    void observe(RouteStep result, const Destination& next) {
        if (next != destination) {
            blocked = unavailable = false;
            notified = 0;
            destination = next;
        }
        if (result == RouteStep::Unavailable) {
            if (!unavailable) Log(Area::Walker, Severity::Warning, "Could not queue a step towards waypoint %d. Will retry.", std::get<1>(next)+1);
            unavailable = true;
            return;
        }
        const auto& [player, index, x, y, z, type] = next;
        if (result != RouteStep::NoPath) {
            if (blocked || unavailable) Log(Area::Walker, "A step towards waypoint %d was queued again.", index+1);
            blocked = unavailable = false;
            notified = 0;
            return;
        }
        const unsigned channels = AlarmChannels(walkerPathAlarm, discordAlarms.Rules().Enabled(DiscordAlarm::Path));
        notified &= channels;
        const unsigned pending = channels & ~notified;
        if (!blocked || pending) {
            char message[144];
            snprintf(message,sizeof(message),"No path to waypoint %d (%s) at (%d, %d, %d).",index+1,GetWpTypeName(type),x,y,z);
            if (!blocked) Log(Area::Walker, Severity::Warning, "%s", message);
            if (pending) { RingAlarm(pending, DiscordAlarm::Path, message, message, player); notified |= pending; }
        }
        blocked = true;
    }
};
// Shared by the worker's route, pursuit and training movements.
static Knightmare::Routing::StepPacer walkPacer;
static std::vector<int> PlanPursuit(int px,int py,int pz);
static bool QueueRouteStep(int next);
static bool ApproachCorpse(int px,int py,int pz,const PendingCorpse& body);

struct PursuitProgress {
    DWORD character = 0, target = 0;
    int floor = -1;
    unsigned epoch = 0;
    size_t shortest = SIZE_MAX;
    ULONGLONG improvedAt = 0;

    bool stalled(DWORD player, DWORD creature, int z, unsigned currentEpoch, size_t pathSize, ULONGLONG now) {
        if (player != character || creature != target || z != floor || epoch != currentEpoch)
            *this = {player, creature, z, currentEpoch, SIZE_MAX, now};
        // An empty path means unreachable. A one-cell path means already in melee.
        if (pathSize == 1) { *this = {}; return false; }
        if (pathSize && pathSize < shortest) {
            shortest = pathSize;
            improvedAt = now;
        }
        return now - improvedAt >= 6000;
    }
};
// A chase can satisfy the current waypoint in route order, using actual player steps.
static bool PassedDuringChase(const Waypoint& wp, const Waypoint& next,
                              Knightmare::Routing::Location from, Knightmare::Routing::Location to) {
    if (!to.character || from.character != to.character || from.z != to.z || wp.z != to.z ||
        (wp.type != WPT_NODE && wp.type != WPT_STAND) || wp.awaitingFloor || wp.finalStepAt) return false;
    const int dx = to.x-from.x, dy = to.y-from.y;
    if (std::max(abs(dx),abs(dy)) != 1) return false;
    const int x = to.x-wp.x, y = to.y-wp.y;
    const int distance = std::max(abs(x),abs(y));
    if (distance <= ArrivalRadius(wp)) return true;
    // Allow a one-tile detour around a node only when crossing it toward the next travel point.
    if (wp.type != WPT_NODE || distance > 2 || next.z != to.z ||
        (next.type != WPT_NODE && next.type != WPT_STAND)) return false;
    const int aheadX = next.x-wp.x, aheadY = next.y-wp.y;
    const int before = (from.x-wp.x)*aheadX + (from.y-wp.y)*aheadY;
    const int after = x*aheadX + y*aheadY;
    return before <= 0 && after > 0;
}

static void TickWalker() {
    static WalkerPathNotice notice;
    static PursuitProgress pursuit;
    static Knightmare::Routing::Location previousChaseTile{};
    static unsigned chaseEpoch = 0;
    static int chaseWaypoint = -1;
    static int chaseX = 0, chaseY = 0;
    static WPType chaseType = WPT_NODE;
    static std::string_view lastActivity;
    static int lastRouteWaypoint = -1;
    auto report = [](std::string_view activity) {
        if (activity != lastActivity) {
            Log(Area::Walker, "%s", activity.data());
            lastActivity = activity;
        }
    };
    if (!g_cavebot || !g_tibia) { chaseWaypoint = -1; pursuit = {}; notice = {}; lastActivity = {}; lastRouteWaypoint = -1; return; }
    if (g_trainingMode) { chaseWaypoint = -1; pursuit = {}; report("Route on hold while the trainer controls movement."); return; }

    int px = MemInt(ADDR_PLAYER_X);
    int py = MemInt(ADDR_PLAYER_Y);
    int pz = 0;
    if (px < 100 || py < 100 || !MemR(ADDR_PLAYER_Z, &pz, sizeof(pz)) || pz < 0 || pz > 15) {
        report("Waiting for the character position.");
        return;
    }



    // --- Movement state ---
    static int        s_lastPx         = 0;
    static int        s_lastPy         = 0;
    static ULONGLONG  s_timeSinceMove  = 0;
    static ULONGLONG  s_waitEndTime    = 0;
    static constexpr unsigned WALK_CD     = 280; // ms between walk commands

    bool isMoving = (px != s_lastPx || py != s_lastPy);
    if (isMoving) { s_lastPx = px; s_lastPy = py; s_timeSinceMove = GetTickCount64(); }
    if (s_timeSinceMove == 0) s_timeSinceMove = GetTickCount64();

    std::lock_guard<std::mutex> lk(g_wpMtx);
    if (g_currentWaypoint >= (int)g_waypoints.size()) g_currentWaypoint = 0;

    const auto tickNow=GetTickCount64();
    const Knightmare::Routing::Location here{sessionPlayer, px, py, pz};
    if (waypointRedirected) {
        waypointRedirected=false;
        chaseWaypoint = -1;
        lastRouteWaypoint = -1;
        s_waitEndTime=0;
        s_timeSinceMove=tickNow;
        notice={};
    }
    if (!g_waypoints.empty() && chaseWaypoint == g_currentWaypoint && chaseEpoch == automationEpoch.load()) {
        auto& current = g_waypoints[g_currentWaypoint];
        const int next = (g_currentWaypoint + 1) % static_cast<int>(g_waypoints.size());
        if (next != g_currentWaypoint && current.x == chaseX && current.y == chaseY && current.type == chaseType &&
            PassedDuringChase(current, g_waypoints[next], previousChaseTile, here)) {
            Log(Area::Walker, "Passed waypoint %d during pursuit. Continuing with waypoint %d.", g_currentWaypoint+1, next+1);
            g_currentWaypoint = next;
            notice = {};
            lastRouteWaypoint = -1;
        }
    }
    chaseWaypoint = -1;
    if (g_looterEnabled) {
        std::lock_guard lock(g_corpseMtx);
        auto body = NextCorpse(sessionPlayer, px, py, pz, tickNow);
        if (tickNow < walkerLootUntil || receipt.item || body != g_corpseQueue.end()) {
            pursuit = {};
            report("Route on hold for looting.");
            if (body != g_corpseQueue.end() && g_cacheValid && body->openingCI < 0 && !receipt.item &&
                tickNow >= walkerLootUntil && !isMoving && std::max(abs(body->x-px), abs(body->y-py)) > OpenRange(*body) &&
                walkPacer.Ready(here, tickNow, WALK_CD)) {
                const bool queued = ApproachCorpse(px, py, pz, *body);
                walkPacer.Record(here, tickNow, queued ? RouteStep::Queued : RouteStep::NoPath);
                if (queued && !g_waypoints.empty() && g_waypoints[g_currentWaypoint].z == pz) {
                    auto& wp = g_waypoints[g_currentWaypoint];
                    wp.awaitingFloor = false;
                    wp.ladderAttempts = 0;
                    wp.finalStepAt = 0;
                }
            }
            return;
        }
    }
    if (g_attack && g_inCombat) {
        const bool chasing = g_lastTargetID && g_lastTargetSavedZ == pz &&
            std::max(abs(px-g_lastTargetSavedX), abs(py-g_lastTargetSavedY)) > 1;
        report(chasing ? "Following the combat target." : "Route on hold for combat.");
        if (chasing && !g_waypoints.empty()) {
            const auto& current = g_waypoints[g_currentWaypoint];
            chaseWaypoint = g_currentWaypoint;
            chaseX = current.x;
            chaseY = current.y;
            chaseType = current.type;
            previousChaseTile = here;
            chaseEpoch = automationEpoch.load();
        }
        if (!chasing) pursuit = {};
        if (chasing && !isMoving && walkPacer.Ready(here, tickNow, WALK_CD)) {
            const auto path = PlanPursuit(px, py, pz);
            if (pursuit.stalled(sessionPlayer, g_lastTargetID, pz, automationEpoch.load(), path.size(), tickNow)) {
                if (stalledTarget != g_lastTargetID || stalledOwner != sessionPlayer || tickNow >= stalledUntil) {
                    stalledTarget = g_lastTargetID;
                    stalledOwner = sessionPlayer;
                    stalledUntil = tickNow + 10000;
                    Log(Area::Walker, "No progress toward melee range of %s for 6 seconds. Skipping pursuit for 10 seconds.", g_lastTargetName);
                }
                return;
            }
            const bool queued = path.size() > 1 && QueueRouteStep(path[1]);
            if (queued && !g_waypoints.empty()) {
                auto& wp = g_waypoints[g_currentWaypoint];
                if (wp.z == pz) {
                    wp.awaitingFloor = false;
                    wp.ladderAttempts = 0;
                    wp.finalStepAt = 0;
                }
            }
            walkPacer.Record(here, GetTickCount64(), queued ? RouteStep::Queued : RouteStep::Unavailable);
        }
        return;
    }
    pursuit = {};
    if (g_waypoints.empty()) { notice = {}; report("Waiting for a waypoint to be added."); return; }
    if (tickNow<s_waitEndTime) return;
    Waypoint& wp = g_waypoints[g_currentWaypoint];
    auto advance = [&] {
        notice = {};
        wp.awaitingFloor = false;
        wp.ladderAttempts = 0;
        wp.finalStepAt = 0;
        g_currentWaypoint = (g_currentWaypoint + 1) % (int)g_waypoints.size();
        s_timeSinceMove = GetTickCount64();
    };
    if (wp.type == WPT_LABEL) { advance(); return; }
    if (wp.type == WPT_SCRIPT) {
        std::string label, error;
        if (WaypointLua::run(g_dllDir, wp.text, MemInt(ADDR_HP), MemInt(ADDR_MANA),
                             MemInt(ADDR_CAPACITY), label, error)) {
            if (label.empty()) { advance(); return; }
            auto dest = std::find_if(g_waypoints.begin(), g_waypoints.end(), [&](const Waypoint& w) {
                return w.type == WPT_LABEL && w.text == label;
            });
            if (dest != g_waypoints.end()) {
                g_currentWaypoint = static_cast<int>(dest - g_waypoints.begin());
                return;
            }
            error = "unknown label: " + label;
        }
        Log(Area::Walker, Severity::Warning, "Script %d: %s", g_currentWaypoint + 1, error.c_str());
        g_cavebot = false;
        return;
    }
    if (wp.awaitingFloor && wp.z != pz) {
        Log(Area::Walker, "%s %d changed floor %d to %d.", GetWpTypeName(wp.type), g_currentWaypoint + 1, wp.z, pz);
        advance(); return;
    }
    if (wp.type == WPT_LADDER && wp.awaitingFloor &&
        (px != wp.x || py != wp.y || wp.ladderAttempts >= 3)) {
        Log(Area::Walker, Severity::Warning, "Ladder %d: still on floor %d at (%d,%d) after direct use. Check the item and stack in the preceding log entry. Walker paused.",
            g_currentWaypoint + 1, pz, px, py);
        wp.awaitingFloor = false;
        wp.ladderAttempts = 0;
        g_cavebot = false;
        return;
    }
    // A walk-on stair can report its landing before we ever observe the
    // player standing on the stair at its original floor.
    if (wp.type == WPT_STAND && wp.finalStepAt && GetTickCount64() - wp.finalStepAt <= 5000 &&
        abs(pz - wp.z) == 1 && abs(px - wp.x) <= 1 && abs(py - wp.y) <= 1) {
        Log(Area::Walker, "Stand %d reached via stairs (floor %d to %d).", g_currentWaypoint + 1, wp.z, pz);
        advance();
        return;
    }

    // --- Stall recovery: if not moving for 5s while expected to walk ---
    bool shouldStandStill = (wp.type == WPT_WAIT) || (GetTickCount64() < s_waitEndTime);
    if (!shouldStandStill && !isMoving && GetTickCount64() - s_timeSinceMove > 5000) {

        if (px != wp.x || py != wp.y || pz != wp.z)
            Log(Area::Walker, Severity::Detail, "Waiting for waypoint %d at (%d, %d, %d).", g_currentWaypoint + 1, wp.x, wp.y, wp.z);
        s_timeSinceMove = GetTickCount64();
    }

    if (wp.z != pz) { report("Waiting for the character to reach the waypoint floor."); return; }
    report("Following the waypoint route.");

    int dist  = std::max(abs(px - wp.x), abs(py - wp.y));
    int reach = ArrivalRadius(wp);

    if (dist <= reach) {
        notice = {};
        ULONGLONG now = GetTickCount64();
        if (wp.type == WPT_WAIT) {
            if (wp.radius >= 1000)
                Log(Area::Walker, "Waiting at waypoint %d for %.1f seconds.", g_currentWaypoint+1, wp.radius/1000.0);
            s_waitEndTime = now + wp.radius;
            s_timeSinceMove = now;
        }
        else if (wp.type == WPT_LADDER || wp.type == WPT_USE || wp.type == WPT_ROPE || wp.type == WPT_SHOVEL || wp.type == WPT_HOLE || wp.type == WPT_MACHETE) {

            WORD itemId = 0;
            BYTE stackPos = 0;
            std::string problem;
            if (!FindWaypointUseTarget(wp, itemId, stackPos, problem)) {
                if (!problem.empty()) {
                    Log(Area::Walker, Severity::Warning, "%s %d: %s. Walker paused.", GetWpTypeName(wp.type), g_currentWaypoint + 1, problem.c_str());
                    g_cavebot = false;
                }
                return;
            }
            TibiaPos target = {(WORD)wp.targetX, (WORD)wp.targetY, (BYTE)wp.z};
            if (wp.type == WPT_ROPE || wp.type == WPT_SHOVEL || wp.type == WPT_HOLE || wp.type == WPT_MACHETE) {
                if (!g_cacheValid) return;
                WORD toolId = static_cast<WORD>(wp.type == WPT_ROPE ? g_ropeItemId.load() : g_shovelItemId.load());
                if (wp.type == WPT_MACHETE) toolId = ITEM_MACHETE;
                auto [ci, slot] = FindItemInContainers(toolId);
                if (ci < 0 && wp.type == WPT_MACHETE) {
                    toolId = ITEM_HEAVY_MACHETE;
                    std::tie(ci, slot) = FindItemInContainers(toolId);
                }
                if (ci < 0) {
                    Log(Area::Walker, Severity::Warning, "%s %d: tool %u missing from open containers. Walker paused.",
                        GetWpTypeName(wp.type), g_currentWaypoint + 1, (unsigned)toolId);
                    g_cavebot = false;
                    return;
                }
                Log(Area::Walker, "%s %d: tool %u in container %d slot %d, target %u at (%d,%d,%d), stack %u.",
                    GetWpTypeName(wp.type), g_currentWaypoint + 1, (unsigned)toolId, ci, slot,
                    (unsigned)itemId, wp.targetX, wp.targetY, wp.z, (unsigned)stackPos);
                if (!UseItemWithDirect(ContainerPos(ci, slot), toolId, static_cast<BYTE>(slot), target, itemId, stackPos)) {
                    Log(Area::Walker, Severity::Error, "UseItemWith call failed. Walker paused.");
                    g_cavebot = false;
                    return;
                }
            } else {
                Log(Area::Walker, "%s %d: use item %u at (%d,%d,%d), stack %u.",
                    GetWpTypeName(wp.type), g_currentWaypoint + 1, (unsigned)itemId, wp.targetX, wp.targetY, wp.z, (unsigned)stackPos);
                UseItemDirect(target, itemId, stackPos, 0);
            }
            if (wp.type == WPT_LADDER || wp.type == WPT_ROPE) {
                if (wp.type == WPT_LADDER) ++wp.ladderAttempts;
                wp.awaitingFloor = true;
                s_waitEndTime = now + 1500;
                return;
            }
            s_waitEndTime = now + 500;
        }
        else if (wp.type == WPT_TURN) {
            int facing = -1;
            if (wp.targetY < wp.y) facing = 0;
            else if (wp.targetX > wp.x) facing = 1;
            else if (wp.targetY > wp.y) facing = 2;
            else if (wp.targetX < wp.x) facing = 3;
            if (facing >= 0) PostGameAction(WM_BOT_TURN, facing);
            s_waitEndTime = now + 300;
        }
        advance();
        return;
    }

    {
        if (isMoving || !walkPacer.Ready(here, tickNow, WALK_CD)) return;
        if (lastRouteWaypoint != g_currentWaypoint) {
            Log(Area::Walker, "Heading to waypoint %d of %zu (%s).", g_currentWaypoint + 1, g_waypoints.size(), GetWpTypeName(wp.type));
            lastRouteWaypoint = g_currentWaypoint;
        }
        const RouteStep step = StepToVisibleWaypoint(wp, px, py);
        notice.observe(step, {sessionPlayer,g_currentWaypoint,wp.x,wp.y,wp.z,wp.type});
        if (wp.type == WPT_STAND && step == RouteStep::QueuedToGoal) wp.finalStepAt = GetTickCount64();
        else if (step == RouteStep::Queued) wp.finalStepAt = 0;

        walkPacer.Record(here, GetTickCount64(), step);
    }
}

// ======================= TRAINING NAVIGATION =======================
static void TrainWalkTo(int px,int py,int pz,const TrainSpot& spot,bool moving) {
    const Knightmare::Routing::Location here{sessionPlayer, px, py, pz};
    if (!g_tibia || moving || pz != spot.z || !walkPacer.Ready(here, GetTickCount64(), 600)) return;
    const RouteStep step = StepToVisibleWaypoint({spot.x,spot.y,spot.z,WPT_STAND,0,0,0},px,py);
    walkPacer.Record(here, GetTickCount64(), step);
}
// ======================= BOT TICK: TRAINING LURER =======================
static const char* TrainStateName(TrainState s) {
    switch (s) {
    case TS_IDLE:              return "Idle";
    case TS_AT_ANCHOR:         return "At training spot";
    case TS_WAITING_RESPAWN:   return "Waiting for Respawn";
    case TS_WALKING_TO_LURE:   return "Walking to lure spot";
    case TS_WAITING_AT_LURE:   return "Waiting at lure spot";
    case TS_WALKING_TO_ANCHOR: return "Walking to training spot";
    default:                   return "?";
    }
}

static TrainSpot ResolveTrainingAnchor(int px,int py,const TrainSpot& anchor);
static std::atomic<bool> trainingBesideAnchor{false};
static std::atomic<ULONGLONG> missingTargetDeadline{0};
static void TickTraining() {
    static ULONGLONG nextScan=0;
    static bool waitingForFloor = false;
    if (!g_trainingMode) {
        nextScan=0;
        waitingForFloor=false;
        missingTargetDeadline=0;
        trainingBesideAnchor=false;
        g_adjacentTrainingTargets=0; g_monstersOnScreen=0;
        if (s_trainState != TS_IDLE) {
            s_trainState = TS_IDLE;
            Log(Area::Trainer, "Stopped.");
        }
        return;
    }
    const ULONGLONG now=GetTickCount64();
    if (now<nextScan) return;
    nextScan=now+200;
    const auto spots = ReadTrainingSpots();
    if (!spots.training.set || !spots.lure.set) return;

    int px = MemInt(ADDR_PLAYER_X), py = MemInt(ADDR_PLAYER_Y), pz = MemInt(ADDR_PLAYER_Z);
    if (px < 100) return;

    static int s_tPrevPx = -1, s_tPrevPy = -1;
    bool isMoving = (s_tPrevPx != -1) && (px != s_tPrevPx || py != s_tPrevPy);
    s_tPrevPx = px; s_tPrevPy = py;

    // Count live non-friendly enemies inside the visible 15Ã—11 viewport (Â±7 X, Â±5 Y)
    int liveCount=0, adjacent=0;
    const DWORD localId = GetLocalPlayerId();
    if (!localId) return;
    for (int i = 0; i < MAX_SLOTS; i++) {
        Creature c;
        if (!ReadCreature(i, c)) continue;
        if (c.name[0] == '\0' || c.hpPct == 0) continue;
        if (c.z != pz) continue;
        if (abs(c.x - px) > 7 || abs(c.y - py) > 5) continue;
        if (c.id == localId) continue;
        bool friendly = false;
        for (int f = 0; f < (int)_countof(FRIENDLY) - 1; f++) if (strstr(c.name, FRIENDLY[f])) { friendly = true; break; }
        if (friendly) continue;
        if (TargetPriority(c.name,c.id)<0 || !CanApproachTarget(px,py,pz,c.x,c.y,c.id)) continue;
        liveCount++;
        if (std::max(abs(c.x-px),abs(c.y-py))==1) ++adjacent;

    }
    g_monstersOnScreen = liveCount;
    g_adjacentTrainingTargets=adjacent;

    static ULONGLONG searchDeadline=0;
    static bool returningFromSearch=false;
    if (pz!=spots.training.z || pz!=spots.lure.z) {
        if (!waitingForFloor) Log(Area::Trainer, Severity::Warning, "Waiting for the character to return to the training floor.");
        waitingForFloor = true;
        s_trainState=TS_IDLE;
        missingTargetDeadline=0;
        trainingBesideAnchor=false;
        return;
    }
    waitingForFloor = false;
    const auto phase=s_trainState.load();
    const bool searching=phase==TS_WALKING_TO_LURE || phase==TS_WAITING_AT_LURE;
    const TrainSpot home=searching ? spots.training : ResolveTrainingAnchor(px,py,spots.training);
    const bool atAnchor=px==home.x && py==home.y;
    trainingBesideAnchor=atAnchor && (home.x!=spots.training.x || home.y!=spots.training.y);
    const bool atLure=px==spots.lure.x && py==spots.lure.y;
    if (searching || !atAnchor || adjacent>=2) missingTargetDeadline=0;
    else if (!missingTargetDeadline.load()) missingTargetDeadline=now+3000;
    switch (s_trainState.load()) {
    case TS_IDLE:
        returningFromSearch=false;
        s_trainState=TS_WALKING_TO_ANCHOR;
        break;
    case TS_WALKING_TO_ANCHOR:
        if (!atAnchor) { TrainWalkTo(px,py,pz,home,isMoving); break; }
        if (returningFromSearch && adjacent<2) {
            s_trainRespawnEnd=now+g_respawnWaitMs.load();
            s_trainState=TS_WAITING_RESPAWN;
        } else s_trainState=TS_AT_ANCHOR;
        returningFromSearch=false;
        break;
    case TS_WAITING_RESPAWN:
    case TS_AT_ANCHOR:
        if (!atAnchor) { s_trainState=TS_WALKING_TO_ANCHOR; break; }
        if (adjacent>=2) { s_trainState=TS_AT_ANCHOR; break; }
        if (s_trainState==TS_WAITING_RESPAWN && now<s_trainRespawnEnd) break;
        if (now<missingTargetDeadline.load()) break;
        searchDeadline=now+60000;
        returningFromSearch=true;
        s_trainState=TS_WALKING_TO_LURE;
        break;
    case TS_WALKING_TO_LURE:
        if (adjacent>=2 || now>=searchDeadline) s_trainState=TS_WALKING_TO_ANCHOR;
        else if (atLure) {
            s_trainLureEnd=now+g_lureWaitMs.load();
            s_trainState=TS_WAITING_AT_LURE;
        } else TrainWalkTo(px,py,pz,spots.lure,isMoving);
        break;
    case TS_WAITING_AT_LURE:
        if (adjacent>=2 || now>=s_trainLureEnd) s_trainState=TS_WALKING_TO_ANCHOR;
        break;
    }
    const auto current = s_trainState.load();
    if (current != phase)
        Log(Area::Trainer, "%s. %d training targets in melee range.", TrainStateName(current), adjacent);
}
// ======================= MEMORY CACHE UPDATE =======================
static void UpdateMemoryCaches() {
    const uintptr_t table = ContainerTableAddress();
    memset(g_ContainerCache, 0, sizeof(g_ContainerCache));
    g_cacheValid = table != 0;
    for (int ci = 0; ci < CONTAINER_COUNT && g_cacheValid; ++ci) {
        const uintptr_t address = table + ci * CONTAINER_SIZE;
        DWORD open = 0;
        g_cacheValid = MemR(address, &open, sizeof(open));
        if (g_cacheValid && open) {
            BYTE* record = g_ContainerCache + ci * CONTAINER_SIZE;
            g_cacheValid = MemR(address, record, CONTAINER_SIZE);
            if (!ContainerSlotActive(record)) memset(record, 0, CONTAINER_SIZE);
        }
    }
    if (!g_cacheValid) memset(g_ContainerCache, 0, sizeof(g_ContainerCache));
    std::lock_guard<std::mutex> lock(g_containerSnapshotMutex);
    memcpy(g_publishedContainers, g_ContainerCache, sizeof(g_ContainerCache));
    g_publishedContainersValid = g_cacheValid;
}

// ======================= SETTINGS SAVE / LOAD =======================
enum AlarmKind { PlayerAlarm, PrivateAlarm, HealthAlarm, SkullAlarm, AlarmCount };
static std::atomic<bool> alarmEnabled[AlarmCount]{};
static std::atomic<int> alarmHealthPercent{30};
static std::mutex alarmMutex;
static std::string latestAlarm;
static std::deque<std::string> pendingAlarmNotifications;
static std::condition_variable alarmWake;
static unsigned summarizedAlarms=0;
static bool pendingDisconnect=false, stopNotifications=false;
static void ToggleMasterPause() {
    bool paused;
    {
        std::lock_guard<std::mutex> lock(alarmMutex);
        paused = !(automationEpoch.fetch_add(1) & 1u);
        if (paused) {
            discordAlarms.ClearPending();
            pendingDisconnect = false;
            pendingAlarmNotifications.clear();
            summarizedAlarms = 0;
        }
    }
    alarmWake.notify_one();
    Log(Area::Controls, "Automation %s.", paused ? "paused" : "resumed");
}
static void NotifyCharacterEvent(DiscordAlarm kind, const std::string& message, std::string subject) {
    std::lock_guard lock(alarmMutex);
    if (ActionsAllowed()) discordAlarms.Enqueue(kind, message, sessionPlayer, std::move(subject));
}

struct CharacterLife {
    DWORD owner = 0;
    bool alive = false;

    bool Observe(DWORD player, DWORD hp, DWORD maximum) {
        if (owner != player) { owner = player; alive = false; }
        if (!player || !maximum || hp > maximum) return false;
        const bool died = alive && hp == 0;
        alive = hp > 0;
        return died;
    }
};

static void CheckCharacterDeath() {
    static CharacterLife life;
    const DWORD player = sessionPlayer;
    if (!player) { life = {}; return; }
    DWORD hp = 0, maximum = 0;
    if (!MemR(ADDR_HP, &hp, sizeof(hp)) || !MemR(ADDR_MAX_HP, &maximum, sizeof(maximum))) return;
    if (GetLocalPlayerId() != player || MemDW(Tibia772::ConnectionStatus) != 8) { life = {}; return; }
    if (life.Observe(player, hp, maximum)) {
        Log(Area::Session, "Character died (0/%lu HP).", maximum);
        NotifyCharacterEvent(DiscordAlarm::Death, "Your character died.");
    }
}

struct InventoryNoticeState {
    DWORD player = 0, mainType = 0, goldType = 0;
    int limit = 0;
    bool low = false, mainFull = false, goldFull = false;
};

static bool EnteredCondition(bool& previous, bool current) {
    const bool entered = current && !previous;
    previous = current;
    return entered;
}

static void CheckInventoryNotifications(bool sampled, bool offline) {
    static InventoryNoticeState state;
    static ULONGLONG next = 0;
    if (offline) { state = {}; next = 0; return; }
    if (!sampled) return;
    if (state.player != sessionPlayer) { state = {}; state.player = sessionPlayer; next = 0; }
    const auto now = GetTickCount64();
    if (now < next) return;
    next = now + 500;
    const auto rules = discordAlarms.Rules();
    if (state.limit != rules.capacityLimit || !rules.Enabled(DiscordAlarm::LowCapacity)) state.low = false;
    state.limit = rules.capacityLimit;
    if (rules.Enabled(DiscordAlarm::LowCapacity)) {
        DWORD cap = 0;
        if (MemR(ADDR_CAPACITY, &cap, sizeof(cap)) && EnteredCondition(state.low, cap < static_cast<DWORD>(state.limit)))
            NotifyCharacterEvent(DiscordAlarm::LowCapacity, "Free capacity is " + std::to_string(cap) +
                " (below " + std::to_string(state.limit) + ").");
    }
    if (!rules.Enabled(DiscordAlarm::FullBags)) { state.mainFull = state.goldFull = false; return; }
    if (!g_cacheValid) return;
    const DWORD main = MainType(), gold = GoldType();
    const int mainCI = FindContainerCI(g_mainContainerCI, main, g_goldContainerCI);
    const int goldCI = FindContainerCI(g_goldContainerCI, gold, mainCI);
    auto checkBag = [](int ci, DWORD type, DWORD& lastType, bool& full, const char* role) {
        if (type != lastType) { full = false; lastType = type; }
        if (ci < 0) return;
        const BYTE* record = g_ContainerCache + ci * CONTAINER_SIZE;
        const DWORD count = *reinterpret_cast<const DWORD*>(record + 56);
        const auto capacity = static_cast<DWORD>(BagCapacity(record));
        if (count <= capacity && EnteredCondition(full, count == capacity))
            NotifyCharacterEvent(DiscordAlarm::FullBags, std::string(role) + " container is full: " +
                BackpackLabel(type) + " (" + std::to_string(capacity) + " slots).", role);
    };
    checkBag(mainCI, main, state.mainType, state.mainFull, "Main");
    checkBag(goldCI, gold, state.goldType, state.goldFull, "Gold");
}

static void TickCharacterReport(bool sampled, bool offline) {
    static std::string reportCharacterName;
    static DWORD owner = 0;
    static ULONGLONG next = 0;
    if (!sampled) {
        discordAlarms.InvalidateReport();
        if (offline && owner) {
            owner = 0;
            reportCharacterName.clear();
            next = 0;
        }
        return;
    }
    const auto now = GetTickCount64();
    if (owner == sessionPlayer && now < next) return;
    const bool changed = owner != sessionPlayer;
    owner = sessionPlayer;
    next = now + 1000;
    if (changed) {
        discordAlarms.InvalidateReport();
        reportCharacterName.clear();
    }
    if (reportCharacterName.empty()) {
        for (int slot = 0; slot < MAX_SLOTS; ++slot) {
            Creature entry{};
            if (!ReadCreature(slot, entry) || entry.id != owner || !entry.name[0]) continue;
            reportCharacterName = entry.name;
            break;
        }
    }
    if (reportCharacterName.empty() || mainChain.ci >= 0 || goldChain.ci >= 0 || !discordAlarms.WantsReport(owner)) return;
    Knightmare::ReportInventory inventory;
    if (g_cacheValid) {
        for (int ci = 0; ci < CONTAINER_COUNT; ++ci) {
            const auto* bag = g_ContainerCache + ci * CONTAINER_SIZE;
            if (!ContainerSlotActive(bag) || !BackpackType(ContainerType(bag))) continue;
            const auto slots = BagCapacity(bag);
            const auto used = *reinterpret_cast<const DWORD*>(bag + 56);
            if (used > DWORD(slots)) continue;
            ++inventory.openBags;
            inventory.freeSlots += slots - int(used);
        }
    }
    DWORD cap;
    std::optional<unsigned> capacity;
    if (MemR(ADDR_CAPACITY, &cap, sizeof(cap))) capacity = cap;
    if (GetLocalPlayerId() != owner || MemDW(Tibia772::ConnectionStatus) != 8 || !ActionsAllowed()) return;
    discordAlarms.SubmitReport(owner, Knightmare::FormatCharacterReport(reportCharacterName,
        sessionSheet.current, capacity, inventory, g_xpPerHour.load(), sessionSheet.totals, static_cast<long long>(std::time(nullptr))));
}

static void RingLocalAlarm(DiscordAlarm kind, const std::string& message) {
    {
        std::lock_guard<std::mutex> lock(alarmMutex);
        if (!ActionsAllowed()) return;
        latestAlarm=message;
        if (kind==DiscordAlarm::Disconnect && !pendingDisconnect) pendingDisconnect=true;
        else if (pendingAlarmNotifications.size()<2) pendingAlarmNotifications.push_back(message);
        else ++summarizedAlarms;
    }
    alarmWake.notify_one();
    MessageBeep(MB_ICONEXCLAMATION);
    Log(Area::Alarms, Severity::Warning, "%s",message.c_str());
}

static void RingAlarm(unsigned channels, DiscordAlarm kind, const std::string& message, std::string subject, DWORD character) {
    if (channels & DiscordChannel) {
        std::lock_guard lock(alarmMutex);
        if (!ActionsAllowed()) return;
        discordAlarms.Enqueue(kind, message, character ? character : sessionPlayer, std::move(subject));
    }
    if (channels & LocalChannel) RingLocalAlarm(kind, message);
}

// Only the UI thread owns the tray icon. Retry registration if Explorer restarts.
static NOTIFYICONDATAW AlarmIcon(HWND window) {
    NOTIFYICONDATAW icon{};
    icon.cbSize=sizeof(icon);
    icon.hWnd=window;
    icon.uID=1;
    return icon;
}

bool ShowKnightmareToast(HMODULE module,const std::wstring& body) noexcept;
static void DeliverAlarmNotifications(HWND window,const std::deque<std::string>& messages) {
    auto icon=AlarmIcon(window);
    icon.uFlags=NIF_INFO;
    static HICON helm=LoadIconW(g_hModule,MAKEINTRESOURCEW(103));
    icon.hBalloonIcon=helm;
    icon.dwInfoFlags=(helm ? NIIF_USER|NIIF_LARGE_ICON : NIIF_WARNING)|NIIF_NOSOUND;
    wcscpy_s(icon.szInfoTitle,L"Knightmare alarm");
    std::wstring body;
    for (const auto& message:messages) {
        std::wstring line(message.size(),L'\0');
        const int count=MultiByteToWideChar(CP_ACP,0,message.data(),static_cast<int>(message.size()),line.data(),static_cast<int>(line.size()));
        line.resize(count);
        if (!body.empty()) body+=L"\n";
        body+=line;
    }
    if (ShowKnightmareToast(g_hModule,body)) {
        icon.uFlags=NIF_ICON|NIF_TIP;
        icon.hIcon=helm;
        wcscpy_s(icon.szTip,L"Knightmare alarms");
        if (!Shell_NotifyIconW(NIM_MODIFY,&icon)) Shell_NotifyIconW(NIM_ADD,&icon);
        return;
    }
    wcsncpy_s(icon.szInfo,body.c_str(),_TRUNCATE);
    if (!Shell_NotifyIconW(NIM_MODIFY,&icon)) {
        icon.uFlags|=NIF_ICON|NIF_TIP;
        icon.hIcon=helm ? helm : LoadIconW(nullptr,MAKEINTRESOURCEW(32515));
        wcscpy_s(icon.szTip,L"Knightmare alarms");
        if (!Shell_NotifyIconW(NIM_ADD,&icon)) Log(Area::Alarms, Severity::Warning, "Windows could not display the notification.");
    }
}
static void NotificationWorker(HWND window) {
    std::unique_lock<std::mutex> lock(alarmMutex);
    for (;;) {
        alarmWake.wait(lock,[]{return stopNotifications || pendingDisconnect || !pendingAlarmNotifications.empty();});
        if (!pendingDisconnect && pendingAlarmNotifications.empty()) return;
        const auto batchEpoch = automationEpoch.load();
        alarmWake.wait_for(lock,std::chrono::milliseconds(150),[&]{return stopNotifications || batchEpoch != automationEpoch.load();});
        if (batchEpoch != automationEpoch.load()) continue;
        std::deque<std::string> batch;
        batch.swap(pendingAlarmNotifications);
        if (std::exchange(pendingDisconnect,false)) batch.push_front("Character disconnected");
        if (summarizedAlarms) batch.push_back("Additional alarms: "+std::to_string(std::exchange(summarizedAlarms,0u)));
        lock.unlock();
        if (!batch.empty() && automationEpoch.load() == batchEpoch) DeliverAlarmNotifications(window,batch);
        lock.lock();
    }
}
static void TickAlarms();
static std::string SettingsPath() { return g_dllDir + "knightmare_settings.txt"; }

static std::atomic<bool> trainerEnabledAttack{false}, trainerEnabledHealing{false};
static std::mutex profileTickMutex, profileDialogMutex;
static bool SaveSettings(const std::filesystem::path& path=SettingsPath(), bool profile=false) {
    if (!profile) {
        std::ifstream previous(path);
        std::string header;
        if (std::getline(previous,header) && header=="knightmareProfile 1") profile=true;
    }
    wchar_t tempPath[MAX_PATH];
    if (!GetTempFileNameW(path.has_parent_path() ? path.parent_path().c_str() : L".", L"knm", 0, tempPath)) {
        Log(Area::Settings, Severity::Error, "Cannot create temporary file (Windows error %lu).", GetLastError());
        return false;
    }
    std::ofstream f{std::filesystem::path(tempPath)};
    if (!f) {
        DeleteFileW(tempPath);
        Log(Area::Settings, Severity::Error, "Cannot open temporary file for writing.");
        return false;
    }
    if (profile) {
        f << "knightmareProfile 1\n";
        f << "modules " << g_attack << ' ' << g_looterEnabled << ' ' << g_autoHeal << ' ' << g_cavebot << ' ' << g_trainingMode << '\n';
        f << "utilities " << g_eat << ' ' << g_mana << ' ' << g_light << ' ' << g_idle << ' ' << maintainHaste << '\n';
        f << "trainerOwnership " << trainerEnabledAttack << ' ' << trainerEnabledHealing << '\n';
        f << "verbose " << g_debugMode << '\n';
    }
    f << "mainCI " << (int)g_mainContainerCI << "\n";
    f << "trainerGoal " << goalMode << ' ' << goalSkill << ' ' << goalLevel << ' ' << goalMinutes << '\n';
    f << "goldCI " << (int)g_goldContainerCI << "\n";
    f << "mainBpId " << (DWORD)g_mainBpItemId << "\n";
    f << "goldBpId " << (DWORD)g_goldBpItemId << "\n";
    f << "capLimit " << (int)g_capLimitEnabled << "\n";
    f << "minCap " << (int)g_minCapThreshold << "\n";
    {
        std::lock_guard<std::mutex> lock(g_settingsMtx);
        f << "manaSpell " << g_manaSpell << "\n";
    }
    f << "manaCost " << (int)g_manaCost << "\n";
    f << "hasteChoice " << hasteChoice.load() << '\n';
    f << "curePoison " << curePoison.load() << '\n';
    f << "manaPct " << (int)g_manaPct << "\n";
    f << "limitEatingByFood " << limitEatingByFood.load() << '\n';
    f << "eatThresholdPct " << g_eatThresholdPct << "\n";
    f << "useTargetList " << (int)(bool)g_useTargetList << "\n";
    {
        std::lock_guard<std::mutex> lk(g_targetMtx);
        for (auto& t : g_targetList)
            f << "target " << t.priority << " " << t.name << "\n";
    }
    {
        std::lock_guard<std::mutex> lk(g_lootMtx);
        for (auto& li : g_customLootList)
            f << "lootitem " << li.id << " " << li.name << "\n";
    }
    {
        std::lock_guard<std::mutex> lk(g_healMtx);
        for (auto& r : g_healRules)
            f << (r.action==HealAction::Spell ? "healrule " : r.action==HealAction::IntenseRune ? "healIH " : "healUH ") << r.value << " " << (int)r.op << " "
            << (int)r.metric << " " << r.manaCost << " " << r.spell << "\n";
    }
    {
        std::lock_guard<std::mutex> lk(g_corpseMtx);
        for (auto& e : g_corpseTable)
            f << "corpseid " << e.corpseId << " " << e.name << "\n";
    }
    const auto spots = ReadTrainingSpots();
    if (spots.training.set)
        f << "anchorSpot " << spots.training.x << " " << spots.training.y << " " << spots.training.z << "\n";
    if (spots.lure.set)
        f << "lureSpot " << spots.lure.x << " " << spots.lure.y << " " << spots.lure.z << "\n";
    f << "alarms";
    for (const auto& enabled:alarmEnabled) f << ' ' << enabled.load();
    f << ' ' << alarmHealthPercent.load() << '\n';
    f << "walkerPathAlarm " << walkerPathAlarm.load() << '\n';
    f << "disconnectAlarm " << disconnectAlarm.load() << '\n';
    f << "lureWaitMs " << (int)g_lureWaitMs << "\n";
    f << "respawnWaitMs " << (int)g_respawnWaitMs << "\n";
    {
        std::lock_guard<std::mutex> lk(g_wpMtx);
        for (const auto& wp : g_waypoints)
            f << "waypoint " << int(wp.type) << ' ' << wp.x << ' ' << wp.y << ' ' << wp.z << ' '
              << wp.radius << ' ' << wp.targetX << ' ' << wp.targetY << ' ' << std::quoted(wp.text) << '\n';
    }
    if (profile) f << "endProfile 1\n";
    f.close();
    if (!f) {
        Log(Area::Settings, Severity::Error, "Write failed. Previous settings retained.");
        DeleteFileW(tempPath);
        return false;
    }
    if (!MoveFileExW(tempPath, path.c_str(), MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH)) {
        Log(Area::Settings, Severity::Error, "Replace failed (Windows error %lu).", GetLastError());
        DeleteFileW(tempPath);
        return false;
    }
    const auto name = path.filename().u8string();
    Log(Area::Settings, "Saved settings to %s.", reinterpret_cast<const char*>(name.c_str()));
    return true;
}

// Default corpse IDs sourced from server data files (Tibia Data\monster\*.xml).
// Written to monsterid.ini on first run if the file doesn't already exist.
static const char* DEFAULT_MONSTER_IDS =
"; Knightmare - Monster Corpse Item IDs (auto-generated)\n"
"; Format: Monster Name = Corpse Item ID\n"
"; Edit freely - the bot reads this file at startup.\n"
";\n"
"; Vermin\n"
"Rat = 3994\n"
"Cave Rat = 3994\n"
"Rotworm = 4005\n"
"Larva = 4191\n"
"Bug = 4083\n"
";\n"
"; Arachnids\n"
"Spider = 3988\n"
"Poison Spider = 4029\n"
"Tarantula = 4385\n"
"Giant Spider = 4038\n"
"Scorpion = 4078\n"
"The Old Widow = 4038\n"
";\n"
"; Reptiles\n"
"Snake = 3998\n"
"Cobra = 4188\n"
"Crocodile = 4342\n"
"Lizard Sentinel = 4324\n"
"Lizard Snakecharmer = 4327\n"
"Lizard Templar = 4321\n"
";\n"
"; Animals\n"
"Wolf = 4007\n"
"War Wolf = 4150\n"
"Winter Wolf = 4105\n"
"Bear = 4030\n"
"Polar Bear = 4074\n"
"Lion = 4070\n"
"Tiger = 4357\n"
"Deer = 4016\n"
"Dog = 4020\n"
"Badger = 4224\n"
"Skunk = 4227\n"
"Hyaena = 4200\n"
"Rabbit = 4173\n"
"Pig = 4116\n"
"Sheep = 4086\n"
"Black Sheep = 4095\n"
"Panda = 4351\n"
"Elephant = 4360\n"
"Yeti = 4236\n"
";\n"
"; Birds\n"
"Flamingo = 4366\n"
"Parrot = 4379\n"
"Chicken = 4330\n"
"Terror Bird = 4382\n"
";\n"
"; Insects\n"
"Wasp = 4080\n"
"Centipede = 4354\n"
"Carniphila = 4345\n"
"Spit Nettle = 4391\n"
"Crab = 4318\n"
"Bat = 4363\n"
";\n"
"; Undead\n"
"Skeleton = 4024\n"
"Demon Skeleton = 3990\n"
"Ghoul = 4034\n"
"Mummy = 4130\n"
"Vampire = 4137\n"
"Ghost = 4094\n"
"Crypt Shambler = 4209\n"
"Banshee = 4179\n"
"Lich = 4206\n"
"Bonebeast = 4212\n"
";\n"
"; Trolls\n"
"Troll = 3987\n"
"Frost Troll = 4109\n"
"Swamp Troll = 4176\n"
";\n"
"; Goblins\n"
"Goblin = 4121\n"
";\n"
"; Orcs\n"
"Orc = 4001\n"
"Orc Warrior = 4043\n"
"Orc Berserker = 4045\n"
"Orc Spearman = 4101\n"
"Orc Shaman = 4041\n"
"Orc Leader = 4119\n"
"Orc Rider = 4153\n"
"Orc Warlord = 4148\n"
";\n"
"; Dwarves\n"
"Dwarf = 4141\n"
"Dwarf Soldier = 4166\n"
"Dwarf Guard = 4164\n"
"Dwarf Geomancer = 4168\n"
";\n"
"; Cyclops\n"
"Cyclops = 3989\n"
";\n"
"; Minotaurs\n"
"Minotaur = 4011\n"
"Minotaur Archer = 4052\n"
"Minotaur Guard = 4057\n"
"Minotaur Mage = 4047\n"
";\n"
"; Elves\n"
"Elf = 4126\n"
"Elf Scout = 4162\n"
"Elf Arcanist = 4160\n"
";\n"
"; Humans\n"
"Amazon = 4247\n"
"Valkyrie = 4247\n"
"Priestess = 4247\n"
"Witch = 4247\n"
"Assassin = 4240\n"
"Bandit = 4240\n"
"Smuggler = 4240\n"
"Wild Warrior = 4240\n"
"Dark Monk = 4240\n"
"Monk = 4240\n"
"Hunter = 4240\n"
"Hero = 4240\n"
"Black Knight = 4240\n"
"Warlock = 4240\n"
"Necromancer = 4240\n"
"Stalker = 4240\n"
";\n"
"; Dragons\n"
"Dragon = 4025\n"
"Dragon Lord = 4062\n"
";\n"
"; Demons / Djinn\n"
"Demon = 4097\n"
"Fire Devil = 4067\n"
"Blue Djinn = 4182\n"
"Green Djinn = 4170\n"
"Efreet = 4218\n"
"Marid = 4221\n"
";\n"
"; Elementals\n"
"Fire Elemental = 2118\n"
"Slime = 2121\n"
"Stone Golem = 4133\n"
"Gargoyle = 4203\n"
";\n"
"; Beholders\n"
"Beholder = 4089\n"
"Elder Beholder = 4233\n"
"Gazer = 4230\n"
"The Evil Eye = 4233\n"
";\n"
"; Serpents\n"
"Serpent Spawn = 4388\n"
"Hydra = 4348\n"
";\n"
"; Apes\n"
"Kongra = 4333\n"
"Sibang = 4339\n"
"Merlkin = 4336\n"
";\n"
"; Scarabs\n"
"Scarab = 4194\n"
"Ancient Scarab = 4185\n"
";\n"
"; Dworcs\n"
"Dworc Fleshhunter = 4372\n"
"Dworc Venomsniper = 4375\n"
"Dworc Voodoomaster = 4369\n"
";\n"
"; Bosses\n"
"Demodras = 4062\n"
"Ferumbras = 4240\n"
"Morgaroth = 4097\n"
"Orshabaal = 4097\n"
"Infernatil = 4097\n"
"General Murius = 4057\n"
"The Horned Fox = 4057\n"
"Necropharus = 4240\n"
"Dharalion = 4160\n"
"Grorlam = 4133\n"
";\n"
"; Pharaohs\n"
"Ashmunrah = 4215\n"
"Dipthrah = 4215\n"
"Omruc = 4197\n"
"Rahemos = 4215\n"
"Thalas = 4197\n"
"Mahrdis = 4197\n"
"Morguthis = 4197\n"
"Vashresamun = 4197\n"
";\n"
"; Misc\n"
"The Halloween Hare = 4173\n"
"Behemoth = 4112\n"
"Demon Skeleton = 3990\n";

static bool ParseNamedId(std::string_view line, std::string& name, DWORD& id) {
    constexpr std::string_view whitespace = " \t\r";
    const size_t first = line.find_first_not_of(whitespace);
    if (first == line.npos || line[first] == ';' || line[first] == '#') return false;
    const size_t equals = line.find('=', first);
    if (equals == line.npos || equals == first) return false;
    const auto key = line.substr(first, equals - first);
    auto value = line.substr(equals + 1);
    const size_t start = value.find_first_not_of(whitespace);
    if (start == value.npos) return false;
    value.remove_prefix(start);
    if (value.front() == '+') value.remove_prefix(1);
    DWORD parsed = 0;
    const auto end = value.data() + value.size();
    const auto result = std::from_chars(value.data(), end, parsed);
    if (result.ec != std::errc{} || parsed == 0) return false;
    const std::string_view suffix(result.ptr, static_cast<size_t>(end - result.ptr));
    const size_t extra = suffix.find_first_not_of(whitespace);
    if (extra != suffix.npos && suffix[extra] != ';' && suffix[extra] != '#') return false;
    name.assign(key.substr(0, key.find_last_not_of(whitespace) + 1));
    id = parsed;
    return true;
}

// Loads corpse IDs from monsterid.ini next to the DLL.
// Creates the file with defaults if it doesn't exist yet.
static void LoadMonsterIds() {
    std::string iniPath = g_dllDir + "monsterid.ini";

    // Create with defaults if missing â€” DLL is self-contained, no manual file copying needed.
    {
        std::ifstream check(iniPath);
        if (!check) {
            std::ofstream fout(iniPath);
            if (fout) {
                fout << DEFAULT_MONSTER_IDS;
                Log(Area::Looter, "Created monsterid.ini at: %s", iniPath.c_str());
            }
            else {
                Log(Area::Looter, Severity::Error, "Could not write monsterid.ini to %s.", iniPath.c_str());
            }
        }
    }

    std::ifstream f(iniPath);
    if (!f) return;
    std::string line;
    std::lock_guard<std::mutex> lk(g_corpseMtx);
    int loaded = 0;
    while (std::getline(f, line)) {
        std::string name;
        DWORD id;
        if (!ParseNamedId(line, name, id)) continue;
        bool exists = false;
        for (auto& e : g_corpseTable) if (_stricmp(e.name, name.c_str()) == 0) { exists = true; break; }
        if (!exists) {
            CorpseEntry e{}; e.corpseId = id; strncpy_s(e.name, name.c_str(), 63);
            g_corpseTable.push_back(e); loaded++;
        }
    }
    Log(Area::Looter, "Loaded %d corpse IDs from %s", loaded, iniPath.c_str());
}

// Loads item name -> ID mappings from itemid.ini next to the DLL.
// Format matches monsterid.ini: "Item Name = TypeID" (comments with ; or #).
// itemid.ini is shipped with the DLL â€” contains ~609 lootable item entries.
static void LoadItemIds() {
    std::string iniPath = g_dllDir + "itemid.ini";
    std::ifstream f(iniPath);
    if (!f) {
        Log(Area::Looter, Severity::Warning, "Item names unavailable. Could not open %s.", iniPath.c_str());
        return;
    }
    std::string line;
    int loaded = 0;
    while (std::getline(f, line)) {
        std::string name;
        DWORD id;
        if (!ParseNamedId(line, name, id)) continue;
        for (char& c : name) c = (char)tolower((unsigned char)c);
        if (g_itemNameTable.emplace(std::move(name), id).second) ++loaded;
    }
    Log(Area::Looter, "Loaded %d item names from itemid.ini", loaded);
}

static const char* TrainerSetupNeeded(const TrainingSpots& spots);
static bool LoadSettings(const std::filesystem::path& path=SettingsPath(), bool profile=false) {
    std::ifstream f(path);
    if (!f) return false;
    struct Settings {
        int goalMode=NoGoal,goalSkill=2,goalLevel=50,goalMinutes=60;
        int mainContainerCI=-1;
        int goldContainerCI=-1;
        DWORD mainBpItemId=2854;
        DWORD goldBpItemId=2853;
        bool capLimitEnabled=false;
        int minCapThreshold=50;
        int manaCost=20;
        int manaPct=90;
        bool useTargetList=false;
        int eatThresholdPct=50;
        TrainSpot anchorSpot{};
        TrainSpot lureSpot{};
        int lureWaitMs=3000;
        int respawnWaitMs=30000;
        int hasteChoice=0;
        bool curePoison=false;
        bool limitEatingByFood=false;
        bool walkerPathAlarm=true;
        bool disconnectAlarm=true;
        int alarmHealthPercent=30;
        std::vector<TargetEntry> targetList;
        std::vector<LootItem> customLootList;
        std::vector<HealRule> healRules;
        std::vector<CorpseEntry> corpseTable;
        std::vector<Waypoint> waypoints;
        std::string spell="utevo lux";
        bool alarms[AlarmCount]{}, modules[5]{}, utilities[5]{};
        bool verbose=false, ownedAttack=false, ownedHeal=false;
    } parsed;
    bool versioned=false, complete=false, recognized=false;
    std::string line;
    while (std::getline(f, line)) {
        if (line.find_first_not_of(" \t\r")==std::string::npos) continue;
        if (complete) return false;
        std::istringstream ss(line);
        std::string key; ss >> key;
        if (key[0]=='#' || key[0]==';') continue;
        if (key == "knightmareProfile") { int version; if (!(ss>>version) || version!=1) return false; versioned=true; }
        else if (key == "endProfile") { int version; if (!(ss>>version) || version!=1) return false; complete=true; }
        else if (key == "modules") { for (auto& v : parsed.modules) ss>>v; }
        else if (key == "utilities") { for (auto& v : parsed.utilities) ss>>v; }
        else if (key == "verbose") ss>>parsed.verbose;
        else if (key == "trainerOwnership") ss>>parsed.ownedAttack>>parsed.ownedHeal;
        else if (key=="trainerGoal") {
            if (!(ss>>parsed.goalMode>>parsed.goalSkill>>parsed.goalLevel>>parsed.goalMinutes) ||
                parsed.goalMode<NoGoal || parsed.goalMode>EitherGoal || parsed.goalSkill<0 || parsed.goalSkill>7 ||
                parsed.goalLevel<1 || parsed.goalMinutes<1) return false;
        }
        else if (key == "mainCI") { int v; if (ss >> v) parsed.mainContainerCI = IsValidContainerIndex(v) ? v : -1; }
        else if (key == "goldCI") { int v; if (ss >> v) parsed.goldContainerCI = IsValidContainerIndex(v) ? v : -1; }
        else if (key == "mainBpId") { DWORD v; if (ss >> v) parsed.mainBpItemId = v; }
        else if (key == "goldBpId") { DWORD v; if (ss >> v) parsed.goldBpItemId = v; }
        else if (key == "capLimit") { int v; if (ss >> v) parsed.capLimitEnabled = (v != 0); }
        else if (key == "minCap") { int v; if (ss >> v) parsed.minCapThreshold = v; }
        else if (key == "manaSpell") {
            std::string s; std::getline(ss, s);
            if (!s.empty() && s[0] == ' ') s.erase(0, 1);
            parsed.spell=s;
        }
        else if (key == "manaCost") { int v; if (ss >> v) parsed.manaCost = v; }
        else if (key == "hasteChoice") { int v; if (ss >> v && v>=0 && v<IM_ARRAYSIZE(hasteSpells)) parsed.hasteChoice=v; }
        else if (key == "curePoison") { bool v; if (ss >> v) parsed.curePoison=v; }
        else if (key == "manaPct") { int v; if (ss >> v) parsed.manaPct = v; }
        else if (key == "limitEatingByFood") { bool v; if (ss >> v) parsed.limitEatingByFood=v; }
        else if (key == "eatThresholdPct") { int v; if (ss >> v) parsed.eatThresholdPct = std::clamp(v, 0, 100); }
        else if (key == "useTargetList") { int v; if (ss >> v) parsed.useTargetList = (v != 0); }
        else if (key == "waypoint") {
            Waypoint wp{};
            int type;
            if (!(ss >> type >> wp.x >> wp.y >> wp.z >> wp.radius >> wp.targetX >> wp.targetY >> std::quoted(wp.text))) return false;
            if (type < WPT_STAND || type > WPT_MACHETE || wp.x < 0 || wp.x > 65535 ||
                wp.y < 0 || wp.y > 65535 || wp.z < 0 || wp.z > 15 || wp.radius < 0 ||
                wp.targetX < 0 || wp.targetX > 65535 || wp.targetY < 0 || wp.targetY > 65535) return false;
            if (type==7) type=WPT_NODE; // Retired weak-node ID in existing route files.
            wp.type=static_cast<WPType>(type);
            if (wp.type==WPT_NODE) wp.radius=1;
            parsed.waypoints.push_back(std::move(wp));
        }
        else if (key == "target") {
            TargetEntry t{};
            if (!(ss >> t.priority)) return false;
            std::string nm;
            if (!std::getline(ss >> std::ws, nm)) { if (!ss.eof()) return false; ss.clear(); }
            strncpy_s(t.name, nm.c_str(), 63);
            parsed.targetList.push_back(t);
        }
        else if (key == "lootitem") {
            LootItem li{};
            if (!(ss >> li.id)) return false;
            std::string nm;
            if (!std::getline(ss >> std::ws, nm)) return false;
            strncpy_s(li.name, nm.c_str(), 63);
            parsed.customLootList.push_back(li);
        }
        else if (key == "healrule" || key == "healIH" || key == "healUH") {
            HealRule r{}; int op, met;
            if (key!="healrule") r.action=key=="healIH" ? HealAction::IntenseRune : HealAction::UltimateRune;
            if (ss >> r.value >> op >> met >> r.manaCost) {
                if ((op != OP_BELOW && op != OP_ABOVE) || (met != MET_PERCENT && met != MET_TOTAL)) return false;
                std::string sp; std::getline(ss, sp);
                if (!sp.empty() && sp[0] == ' ') sp.erase(0, 1);
                strncpy_s(r.spell, sp.c_str(), 63);
                r.op = (HealOperator)op; r.metric = (HealMetric)met;
                parsed.healRules.push_back(r);
            } else return false;
        }
        else if (key == "corpseid") {
            CorpseEntry e{};
            if (!(ss >> e.corpseId)) return false;
            std::string nm;
            if (!std::getline(ss >> std::ws, nm)) return false;
            strncpy_s(e.name, nm.c_str(), 63);
            parsed.corpseTable.push_back(e);
        }
        else if (key == "anchorSpot") {
            int x, y, z; if (ss >> x >> y >> z) parsed.anchorSpot = { x, y, z, true };
        }
        else if (key == "lureSpot") {
            int x, y, z; if (ss >> x >> y >> z) parsed.lureSpot = { x, y, z, true };
        }
        else if (key=="walkerPathAlarm") { bool v; if (ss >> v) parsed.walkerPathAlarm = v; }
        else if (key=="disconnectAlarm") { bool v; if (ss >> v) parsed.disconnectAlarm = v; }
        else if (key=="alarms") {
            bool values[AlarmCount]{};
            int threshold=0;
            if (ss>>values[0]>>values[1]>>values[2]>>values[3]>>threshold) {
                for (int i=0;i<AlarmCount;++i) parsed.alarms[i]=values[i];
                parsed.alarmHealthPercent=std::clamp(threshold,1,100);
            }
        }
        else if (key == "lureWaitMs") { int v; if (ss >> v) parsed.lureWaitMs = std::clamp(v, 1000, 120000); }
        else if (key == "respawnWaitMs") { int v; if (ss >> v) parsed.respawnWaitMs = std::clamp(v, 1000, 300000); }
        else { if (versioned) return false; continue; }
        if (ss.fail() && key!="manaSpell" && key!="healrule" && key!="healIH" && key!="healUH") return false;
        recognized=true;
    }
    if (f.bad() || !recognized || (versioned && !complete)) return false;
    std::scoped_lock lock(g_settingsMtx,g_wpMtx,g_healMtx,g_targetMtx,g_corpseMtx,g_lootMtx);
    mainChain={}; mainChainType=0;
    goldChain={}; goldChainType=0;
    g_mainContainerCI=parsed.mainContainerCI;
    g_goldContainerCI=parsed.goldContainerCI;
    g_mainBpItemId=parsed.mainBpItemId;
    g_goldBpItemId=parsed.goldBpItemId;
    g_capLimitEnabled=parsed.capLimitEnabled;
    g_minCapThreshold=parsed.minCapThreshold;
    g_manaCost=parsed.manaCost;
    g_manaPct=parsed.manaPct;
    g_useTargetList=parsed.useTargetList;
    g_eatThresholdPct=parsed.eatThresholdPct;
    SetTrainingSpots({parsed.anchorSpot, parsed.lureSpot});
    goalMode=parsed.goalMode; goalSkill=parsed.goalSkill; goalLevel=parsed.goalLevel; goalMinutes=parsed.goalMinutes;
    g_lureWaitMs=parsed.lureWaitMs;
    g_respawnWaitMs=parsed.respawnWaitMs;
    hasteChoice=parsed.hasteChoice;
    curePoison=parsed.curePoison;
    limitEatingByFood=parsed.limitEatingByFood;
    walkerPathAlarm=parsed.walkerPathAlarm;
    disconnectAlarm=parsed.disconnectAlarm;
    alarmHealthPercent=parsed.alarmHealthPercent;
    strncpy_s(g_manaSpell,parsed.spell.c_str(),_TRUNCATE);
    for (int i=0;i<AlarmCount;++i) alarmEnabled[i]=parsed.alarms[i];
    // At startup the separately loaded monster catalog supplies any missing entries.
    if (!profile) {
        for (const auto& entry : g_corpseTable)
            if (std::none_of(parsed.corpseTable.begin(),parsed.corpseTable.end(),[&](const auto& e){return !_stricmp(entry.name,e.name);}))
                parsed.corpseTable.push_back(entry);
    }
    std::stable_sort(parsed.targetList.begin(),parsed.targetList.end(),
        [](const TargetEntry& a,const TargetEntry& b){return a.priority<b.priority;});
    AssignTargetRanks(parsed.targetList);
    g_targetList=std::move(parsed.targetList);
    g_customLootList=std::move(parsed.customLootList);
    g_healRules=std::move(parsed.healRules);
    g_corpseTable=std::move(parsed.corpseTable);
    g_waypoints=std::move(parsed.waypoints);
    g_currentWaypoint=0;
    if (profile) {
        if (parsed.modules[4]) {
            if (auto reason=TrainerSetupNeeded(ReadTrainingSpots())) {
                parsed.modules[4]=false;
                if (parsed.ownedAttack) parsed.modules[0]=false;
                if (parsed.ownedHeal) parsed.modules[2]=false;
                parsed.ownedAttack=parsed.ownedHeal=false;
                Log(Area::Settings, Severity::Warning, "Trainer left off: %s.",reason);
            }
        }
        g_attack=parsed.modules[0]; g_looterEnabled=parsed.modules[1]; g_autoHeal=parsed.modules[2];
        g_cavebot=parsed.modules[3]; g_trainingMode=parsed.modules[4];
        trainerEnabledAttack=parsed.ownedAttack; trainerEnabledHealing=parsed.ownedHeal;
        g_eat=parsed.utilities[0]; g_mana=parsed.utilities[1]; g_light=parsed.utilities[2];
        g_idle=parsed.utilities[3]; maintainHaste=parsed.utilities[4]; g_debugMode=parsed.verbose;
        auto state = [](bool enabled) { return enabled ? "on" : "off"; };
        Log(Area::Controls, "Profile applied. Combat %s, looter %s, healer %s, walker %s, trainer %s.",
            state(g_attack), state(g_looterEnabled), state(g_autoHeal), state(g_cavebot), state(g_trainingMode));
    }
    const auto name = path.filename().u8string();
    Log(Area::Settings, "Loaded %s with %zu waypoints, %zu target rules, %zu loot entries and %zu healing rules.",
        reinterpret_cast<const char*>(name.c_str()), g_waypoints.size(), g_targetList.size(), g_customLootList.size(), g_healRules.size());
    return true;
}

static void ChooseSettingsFile(bool save) {
    std::lock_guard<std::mutex> dialogLock(profileDialogMutex);
    if (g_uninjectRequest || !g_running) return;
    wchar_t filename[32768]{};
    if (save) wcscpy_s(filename,L"Knightmare profile.txt");
    OPENFILENAMEW dialog{sizeof(dialog)};
    dialog.hwndOwner=g_hMain;
    dialog.lpstrFile=filename; dialog.nMaxFile=IM_ARRAYSIZE(filename);
    dialog.lpstrFilter=L"Knightmare settings (*.txt)\0*.txt\0All files\0*.*\0";
    dialog.lpstrDefExt=L"txt";
    dialog.lpstrTitle=save ? L"Save Knightmare settings" : L"Load Knightmare settings";
    dialog.Flags=OFN_EXPLORER|OFN_NOCHANGEDIR|OFN_PATHMUSTEXIST|(save ? OFN_OVERWRITEPROMPT : OFN_FILEMUSTEXIST);
    if (!(save ? GetSaveFileNameW(&dialog) : GetOpenFileNameW(&dialog))) {
        if (auto error=CommDlgExtendedError()) Log(Area::Settings, Severity::Error, "File dialog failed (%lu).",error);
        return;
    }
    if (g_uninjectRequest || !g_running) return;
    bool ok;
    {
        std::lock_guard<std::mutex> tickLock(profileTickMutex);
        ok=save ? SaveSettings(filename,true) : LoadSettings(filename,true);
    }
    if (!ok && !save) Log(Area::Settings, Severity::Error, "Could not read the selected profile. Current settings retained.");
    if (!ok) MessageBoxW(g_hMain,save ? L"Could not save this settings file." : L"Could not read this Knightmare settings file. Your current settings have been kept.",L"Knightmare",MB_OK|MB_ICONERROR);
}

// ======================= BOT THREAD =======================
static DWORD WINAPI BotThreadProc(LPVOID);

static bool UpdateOnlineClock(bool sampled) {
    static DWORD clockOwner=0;
    static ULONGLONG started=0;
    const auto now=GetTickCount64();
    DWORD status=0;
    const bool offline=!sampled && MemR(Tibia772::ConnectionStatus,&status,sizeof(status)) && status!=8;
    static std::optional<bool> lastOnline;
    if ((sampled || offline) && lastOnline != sampled) {
        Log(Area::Session, sampled ? "Character online." : "Client reports the character is offline.");
        lastOnline = sampled;
    } else if (sampled && clockOwner && clockOwner != sessionPlayer) {
        Log(Area::Session, "Character changed. Starting a new character summary.");
    }
    if (offline) { clockOwner=0; onlineSeconds=0; }
    if (sampled) {
        if (clockOwner!=sessionPlayer) { clockOwner=sessionPlayer; started=now; }
        onlineSeconds=(now-started)/1000;
    }
    return offline;
}

static bool TickTrainingGoal(bool sampled, bool offline) {
    static ULONGLONG nextRequest=0;
    static unsigned attempts=0;
    static std::string_view lastWait;
    auto waitFor = [](std::string_view reason) {
        if (lastWait != reason) {
            Log(Area::Trainer, "%s", reason.data());
            lastWait = reason;
        }
    };
    const auto now=GetTickCount64();
    if (!ActionsAllowed()) return false;
    if (logoutOwner && (offline || (sampled && logoutOwner!=sessionPlayer))) {
        Log(Area::Trainer, "Goal monitoring ended: %s. Logout shortcut %s.", offline ? "client reported offline" : "character changed", logoutRequested ? "was sent" : "had not been sent");
        g_trainingMode=false;
        if (trainerEnabledHealing) g_autoHeal=false;
        trainerEnabledHealing=trainerEnabledAttack=false;
    }
    if (!g_trainingMode) { logoutOwner=0; logoutRequested=false; return false; }
    if (!sampled) {
        if (logoutOwner) waitFor("Waiting for a character update before requesting logout.");
        return logoutOwner!=0;
    }
    if (!logoutOwner) {
        const int mode=goalMode.load();
        const bool timeReached=HasTimeGoal(mode) && onlineSeconds>=60ULL*goalMinutes.load();
        const bool skillReached=HasSkillGoal(mode) && sessionSheet.current.levels[goalSkill.load()]>=goalLevel;
        if (!timeReached && !skillReached) return false;
        logoutOwner=sessionPlayer;
        logoutRequested=false;
        g_cavebot=false;
        g_attack=false;
        TickAttack(); // Release the current automatic target and its chase.
        if (g_tibia) {
            PostGameAction(WM_BOT_ESCAPE);
        }
        nextRequest=now+250;
        attempts=0;
        lastWait={};
        Log(Area::Trainer, "%s reached. Route movement stopped.",
            timeReached && skillReached ? "Time and skill goals" : timeReached ? "Time goal" : "Skill goal");
    }
    DWORD icons=0;
    if (!g_tibia || !MemR(ADDR_STATUS_FLAGS,&icons,sizeof(icons))) {
        waitFor("Waiting for the game window and character status before requesting logout.");
        return true;
    }
    if (icons & logoutBlocks) {
        waitFor("Combat is blocking logout. Clearing eligible nearby creatures.");
        TickAttack(true);
        return true;
    }
    if (now>=nextRequest) {
        if (PostGameAction(WM_TRAIN_LOGOUT,sessionPlayer)) {
            ++attempts;
            if (attempts == 1 || attempts == 2 || attempts % 6 == 0 || lastWait != "queued")
                Log(Area::Trainer, "Queued logout request %u. Waiting for the client to report offline.", attempts);
            lastWait = "queued";
            nextRequest=now+5000;
        } else waitFor("Could not queue logout. Waiting to retry.");
    }
    return true;
}

static void BotThread() {
    Log(Area::Session, "Session started. Looking for the game window.");
    LoadMonsterIds(); // populate corpse table from monsterid.ini (user settings loaded next, take priority)
    LoadItemIds();    // populate item name -> ID lookup from itemid.ini
    if (!LoadSettings()) {
        std::error_code ec;
        const bool present = std::filesystem::exists(SettingsPath(), ec);
        if (present || ec) Log(Area::Settings, Severity::Warning, "Could not read saved settings. Starting with defaults.");
        else Log(Area::Settings, "First run without saved settings. Starting with defaults.");
    }
    settingsReady = true;
    while (g_running) {
        if (g_uninjectRequest) {
            Log(Area::System, "Detach requested. Cleaning up...");
            break;
        }

        std::unique_lock<std::mutex> tickLock(profileTickMutex);
        // Memory-only ticks â€” run unconditionally, no window handle needed.
        workerEpoch = automationEpoch.load();
        const bool validCharacter=sampleSession();
        CheckCharacterDeath();
        characterOnline=validCharacter;
        TickStats(validCharacter);
        const bool offline = UpdateOnlineClock(validCharacter);
        if (!ActionsAllowed()) {
            tickLock.unlock();
            Sleep(50);
            continue;
        }
        TickLight();
        UpdateMemoryCaches(); // always â€” direct memory read, no window handle needed

        // Walk detection â€” any tile change (manual or cave bot) stamps g_lastWalkTime.
        // TickCorpse and TickLoot read this to avoid sending loot packets mid-step.
        {
            static int s_lastPx = 0, s_lastPy = 0;
            int cx = MemInt(ADDR_PLAYER_X), cy = MemInt(ADDR_PLAYER_Y);
            if (cx > 100 && (cx != s_lastPx || cy != s_lastPy)) {
                g_lastWalkTime = GetTickCount64();
                s_lastPx = cx; s_lastPy = cy;
            }
        }

        TickCharacterReport(validCharacter, offline);
        CheckInventoryNotifications(validCharacter, offline);
        TickAlarms();
        const bool finishingTraining=TickTrainingGoal(validCharacter,offline);
        TickHeal();
        if (!finishingTraining) {
            TickConditionSpells(validCharacter);
            TickAttack();
            TickScanDeadCreatures(); // queue corpses of any dead creature near player
            if (g_cacheValid) TickCorpse();

            TickMana();
            TickEat();
            TickIdle();
            if (g_cacheValid || !g_looterEnabled) TickLooterInit();

            // TickLoot uses MoveItemDirect (in-process call) â€” no window handle needed.
            if (g_cacheValid) TickLoot();
        }

        // Window-dependent ticks (walker uses PostMessage; requires valid g_tibia).
        if (!g_tibia) {
            struct WindowData { DWORD pid; HWND hwnd; };
            WindowData wd = { GetCurrentProcessId(), NULL };
            EnumWindows([](HWND hwnd, LPARAM lParam) -> BOOL {
                WindowData* pData = (WindowData*)lParam;
                DWORD windowPid = 0;
                GetWindowThreadProcessId(hwnd, &windowPid);
                if (windowPid == pData->pid) {
                    char title[256];
                    GetWindowTextA(hwnd, title, sizeof(title));
                    if (IsWindowVisible(hwnd) &&
                        (strstr(title, "Tibia") || strstr(title, "Fibula") || strstr(title, "Ogre")))
                    {
                        pData->hwnd = hwnd; return FALSE;
                    }
                }
                return TRUE;
                }, (LPARAM)&wd);

            g_tibia = wd.hwnd;
            if (g_tibia) {
                InstallWalkSubclass(g_tibia);
                Log(Area::System, "Game window found. Bot active.");
            }
        }
        else {
            RECT r;
            if (!GetClientRect(g_tibia, &r) || r.right == 0) {
                g_tibia = NULL;
            }
            else if (!finishingTraining) {
                TickWalker();
                TickTraining();
            }
        }

        tickLock.unlock();
        Sleep(15);
    }

    workerEpoch.reset();
    // A native file picker can outlive the frame that opened it.
    { std::lock_guard<std::mutex> lock(profileDialogMutex); SaveSettings(); }
    g_idle=false;
    TickIdle();
    g_light=false;
    restoringOnDetach = true;
    TickLight();
    restoringOnDetach = false;
    WaypointLua::shutdown();
    if (g_tibia) {
        if (markedSlimeId.load()) SendMessage(g_tibia,WM_SLIME_MARK,0,0);
        RemoveWalkSubclass(g_tibia);
    }
    std::lock_guard<std::mutex> lock(sessionSheetMutex);
    const auto& totals = sessionSheet.totals;
    Log(Area::Session, "Session ended after %s. Character totals: %llu kills, %llu items and %llu gp.",
        Knightmare::FormatSessionTime(sessionSeconds.load()).c_str(), totals.killCount, totals.itemCount, totals.gold);
}

static DWORD WINAPI GuiThreadProc(LPVOID);
static DWORD WINAPI BotThreadProc(LPVOID) {
    std::thread fileWriter;
    try {
        fileWriter = std::thread([] {
            try { sessionLog.WriteFiles(LogFolder()); }
            catch (const std::exception& e) { sessionLog.SetFileStatus(std::string("File logging stopped: ") + e.what()); }
        });
    } catch (const std::system_error&) {
        sessionLog.SetFileStatus("Could not start file logging");
        Log(Area::System, Severity::Error, "Could not start saving logs to disk.");
    }
    Knightmare::DiscordSettings discordSettings;
    if (!Knightmare::ReadDiscordSettings(discordSettings))
        Log(Area::Alarms, Severity::Warning, "Could not read the saved Discord webhook.");
    discordAlarms.Configure(std::move(discordSettings));
    std::thread discordWorker;
    try {
        discordWorker = std::thread([] {
            discordAlarms.Run(Knightmare::PostDiscordAlarm, [](bool ok, const char* status) {
                Log(Area::Alarms, ok ? Severity::Info : Severity::Warning, "%s", status);
            }, Knightmare::PublishCharacterReport);
        });
    } catch (const std::system_error&) {
        Log(Area::Alarms, Severity::Error, "Could not start Discord delivery.");
        discordAlarms.Stop();
    }
    try {
        std::thread ui([]{
            GuiThreadProc(nullptr);
            g_uninjectRequest=true;
        });
        BotThread();
        g_uninjectRequest=true;
        ui.join();
    } catch (const std::system_error&) {
        Log(Area::System, Severity::Error, "Could not start the interface thread.");
    }
    discordAlarms.Stop();
    if (discordWorker.joinable()) discordWorker.join();
    sessionLog.Finish();
    if (fileWriter.joinable()) fileWriter.join();
    FreeLibraryAndExitThread(g_hModule,0);
}

// ======================= IMGUI GUI =======================
// Layout published in tibianic-dll/include/structures.h (Map_t, Tile_t, Object_t).
struct MapProbeObject { DWORD id, data, extra; };
struct MapProbeTile { DWORD count; MapProbeObject objects[14]; };
// Fibula captures suggest consecutive records along X. Y stride is provisional.
struct MapProbeSnapshot { MapProbeTile tiles[8][14][18]; }; // floor, row, column
static_assert(sizeof(MapProbeTile) == 172);
static_assert(sizeof(MapProbeSnapshot) == 346752);

static Knightmare::ItemCatalog LoadTileItemCatalog() {
    HRSRC resource = FindResourceW(g_hModule, MAKEINTRESOURCEW(101), MAKEINTRESOURCEW(10));
    if (!resource) return {};
    const auto loaded = LoadResource(g_hModule, resource);
    const auto bytes = loaded ? static_cast<const char*>(LockResource(loaded)) : nullptr;
    return bytes ? Knightmare::ParseItemCatalog({bytes, SizeofResource(g_hModule, resource)})
                 : Knightmare::ItemCatalog{};
}

struct TileEntrySummary {
    std::string label;
    uint64_t quantity = 0;
};
using TileContents = std::map<std::pair<DWORD, DWORD>, TileEntrySummary>;

struct TileHistory {
    int x = -1, y = -1, z = -1;
    DWORD player = 0;
    TileContents contents;
    std::string changes;

    void Update(int wx, int wy, int wz, DWORD currentPlayer, TileContents next) {
        std::ostringstream delta;
        if (x == wx && y == wy && z == wz && player == currentPlayer) {
            for (const auto& [key, old] : contents) {
                auto it = next.find(key);
                if (it == next.end())
                    delta << "Removed: " << old.label << " x" << old.quantity << '\n';
                else if (old.quantity != it->second.quantity)
                    delta << "Quantity: " << it->second.label << "  " << old.quantity
                          << " -> " << it->second.quantity << '\n';
            }
            for (const auto& [key, entry] : next)
                if (!contents.count(key))
                    delta << "Added: " << entry.label << " x" << entry.quantity << '\n';
        }
        changes = delta.str();
        x = wx; y = wy; z = wz; player = currentPlayer;
        contents = std::move(next);
    }
};

static const auto& TileCatalog() {
    static const auto catalog = LoadTileItemCatalog();
    return catalog;
}

static std::string LootLabel(DWORD id) {
    const auto& items = TileCatalog();
    auto it = items.find(id);
    if (it != items.end() && !it->second.name.empty()) return it->second.name;
    return "item " + std::to_string(id);
}
static bool IsLootStackable(DWORD id) {
    const auto it=TileCatalog().find(id);
    return IsGold(id) || (it!=TileCatalog().end() && it->second.stackable);
}
static int FoodSeconds(DWORD id) {
    auto it=TileCatalog().find(id);
    return it==TileCatalog().end() ? 0 : it->second.nutrition*12;
}
static const char* FoodName(DWORD id) {
    auto it=TileCatalog().find(id);
    return it==TileCatalog().end() ? "food" : it->second.name.c_str();
}
struct VisibleMap {
    MapProbeSnapshot snapshot;
    DWORD player, x, y, z;
    int ax, ay, az;
    const MapProbeTile& Tile(int dx, int dy) const {
        return snapshot.tiles[az][(ay + dy + 14) % 14][(ax + dx + 18) % 18];
    }
};

static std::string CaptureVisibleMap(VisibleMap& view) {
    const auto base = reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr));
    if (!base) return "Client module unavailable.";
    auto readField = [base](uintptr_t preferred, DWORD& value) {
        return MemR(base + (preferred - Tibia772::PreferredImageBase), &value, sizeof(value));
    };
    DWORD map = 0, player = 0, x = 0, y = 0, z = 0;
    if (!readField(Tibia772::MapPointer, map) || !map ||
        !readField(Tibia772::PlayerId, player) || !player ||
        !readField(Tibia772::PlayerX, x) || !readField(Tibia772::PlayerY, y) ||
        !readField(Tibia772::PlayerZ, z) || !x || !y || x > 65535 || y > 65535 || z > 15)
        return "Map or player position unavailable.";

    auto& snapshot = view.snapshot;
    if (!MemR(map, &snapshot, sizeof(snapshot))) return "Map snapshot unreadable.";
    DWORD current = 0;
    if (!readField(Tibia772::MapPointer, current) || current != map ||
        !readField(Tibia772::PlayerId, current) || current != player ||
        !readField(Tibia772::PlayerX, current) || current != x ||
        !readField(Tibia772::PlayerY, current) || current != y ||
        !readField(Tibia772::PlayerZ, current) || current != z)
        return "Map or player changed during capture. Capture again.";

    int ax = -1, ay = -1, az = -1;
    for (int ix = 0; ix < 18; ++ix) {
        for (int iy = 0; iy < 14; ++iy) {
            for (int iz = 0; iz < 8; ++iz) {
                const auto& tile = snapshot.tiles[iz][iy][ix];
                if (tile.count > 14) continue;
                for (DWORD i = 0; i < tile.count; ++i) {
                    if (tile.objects[i].id != 99 || tile.objects[i].data != player) continue;
                    if (ax >= 0) return "Player ID appears on multiple tiles. Lookup inconclusive.";
                    ax = ix; ay = iy; az = iz;
                    break;
                }
            }
        }
    }
    if (ax < 0) return "No tile has the player ID in its object data. Lookup inconclusive.";
    view.x = x; view.y = y; view.z = z; view.player = player;
    view.ax = ax; view.ay = ay; view.az = az;
    return {};
}

// The first display line of a private speech record is a separate "Name:" label.
static std::string PrivateSender(std::string_view line) {
    const auto end = line.find('\0');
    if (end == line.npos || end < 2 || end > 33 || line[end-1] != ':') return {};
    auto name = line.substr(0, end-1);
    for (unsigned char c : name) {
        if (!((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c >= 128 ||
              c == ' ' || c == '-' || c == 39)) return {};
    }
    if (name.front() == ' ' || name.back() == ' ') return {};
    return std::string(name);
}

// The Fibula client's on-screen speech table has ten records. Sequence numbers
// distinguish repeated messages from records that stay visible for several seconds.
static void CheckPrivateAlarm(unsigned channels,DWORD player,uintptr_t base) {
    static DWORD owner=0,cursor=0;
    static bool armed=false;
    if (!channels || !player) { armed=false; return; }
    constexpr uintptr_t sequenceRva=0x31DDE0, tableRva=0x31DDE8;
    DWORD next=0;
    if (!MemR(base+sequenceRva,&next,sizeof(next))) return;
    if (!armed || owner!=player) { armed=true; owner=player; cursor=next; return; }
    const DWORD delta=next-cursor;
    if (!delta) return;
    std::set<std::string> senders;
    for (int i=0;i<10;++i) {
        const auto record = base + tableRva + 0x1C0*i;
        DWORD header[4]{};
        if (!MemR(record, header, sizeof(header))) return;
        if (!header[0] || header[3] != 4 || header[1]-cursor >= delta) continue;
        char label[40]{};
        senders.insert(MemR(record + 0x20, label, sizeof(label)) ? PrivateSender({label,sizeof(label)}) : std::string{});
    }
    DWORD verified=0;
    if (!MemR(base+sequenceRva,&verified,sizeof(verified)) || verified!=next) return;
    cursor=next;
    if ((channels & LocalChannel) && !senders.empty()) RingLocalAlarm(DiscordAlarm::PrivateMessage, "Incoming private message");
    if (!(channels & DiscordChannel)) return;
    for (const auto& sender : senders) {
        const auto message = sender.empty() ? std::string("Incoming private message (sender unavailable).") :
            "Private message from " + sender + ".";
        NotifyCharacterEvent(DiscordAlarm::PrivateMessage, message, sender);
    }
}
static void TickAlarms() {
    static ULONGLONG nextScan=0;
    const auto now=GetTickCount64();
    if (now<nextScan) return;
    nextScan=now+150;
    static unsigned low=0;
    static DWORD owner=0;
    static std::map<DWORD,unsigned> visible,skulled;
    const auto base=reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr));
    static bool wasOnline=false;
    DWORD status=0;
    if (!MemR(base+Tibia772::ConnectionStatus-Tibia772::PreferredImageBase,&status,sizeof(status))) return;
    const DWORD player=status==8 ? GetLocalPlayerId() : 0;
    const auto rules = discordAlarms.Rules();
    const unsigned disconnect = AlarmChannels(disconnectAlarm, rules.Enabled(DiscordAlarm::Disconnect));
    if (status!=8 && wasOnline && disconnect) RingAlarm(disconnect, DiscordAlarm::Disconnect, "Character disconnected", {}, owner);
    if (player || status!=8) wasOnline=player!=0;
    CheckPrivateAlarm(AlarmChannels(alarmEnabled[PrivateAlarm], rules.Enabled(DiscordAlarm::PrivateMessage)),player,base);
    if (!player || owner!=player) { low=false; visible.clear(); skulled.clear(); owner=player; }
    if (!player) return;
    const unsigned health = AlarmChannels(alarmEnabled[HealthAlarm], rules.Enabled(DiscordAlarm::Health));
    low &= health;
    if (health) {
        DWORD hp=0,max=0;
        if (MemR(ADDR_HP,&hp,sizeof(hp)) && MemR(ADDR_MAX_HP,&max,sizeof(max)) && max && hp<=max) {
            const bool below=hp > 0 && uint64_t(hp)*100<uint64_t(max)*alarmHealthPercent.load();
            if (below && (health & ~low)) RingAlarm(health & ~low, DiscordAlarm::Health, "Low health: "+std::to_string(hp)+" / "+std::to_string(max));
            low=below ? health : 0;
        }
    }
    const unsigned players = AlarmChannels(alarmEnabled[PlayerAlarm], rules.Enabled(DiscordAlarm::Player));
    const unsigned skulls = AlarmChannels(alarmEnabled[SkullAlarm], rules.Enabled(DiscordAlarm::Skull));
    if (!players) visible.clear();
    if (!skulls) skulled.clear();
    if (!players && !skulls) return;
    static VisibleMap view;
    if (!CaptureVisibleMap(view).empty() || view.player!=player) return;
    std::map<DWORD,unsigned> current,marked;
    for (int i=0;i<MAX_SLOTS;++i) {
        Creature c{};
        if (!ReadCreature(i,c) || c.id==player || c.id>=0x40000000u || !c.hpPct || c.z!=int(view.z)) continue;
        const int dx=c.x-int(view.x),dy=c.y-int(view.y);
        if (abs(dx)>7 || abs(dy)>5) continue;
        const auto& tile=view.Tile(dx,dy);
        if (tile.count>14 || std::none_of(tile.objects,tile.objects+tile.count,[&](const auto& o){return o.id==99 && o.data==c.id;})) continue;
        const auto entry=BATTLELIST_START-sizeof(DWORD)+i*BL_ENTRY_SIZE;
        const DWORD skull=MemDW(entry+0x90);
        const unsigned newPlayer = players & ~visible[c.id];
        const unsigned skullChannels = skull >= 1 && skull <= 4 ? skulls : 0;
        const unsigned newSkull = skullChannels & ~skulled[c.id];
        if (players) current[c.id] = players;
        if (skullChannels) marked[c.id] = skullChannels;
        if (newSkull) RingAlarm(newSkull, DiscordAlarm::Skull, std::string("Skulled player: ")+c.name, c.name, player);
        if (newPlayer & ~newSkull) RingAlarm(newPlayer & ~newSkull, DiscordAlarm::Player, std::string("Player on screen: ")+c.name, c.name, player);
    }
    visible.swap(current); skulled.swap(marked);
}
static bool UseHealingRune(HealAction action) {
    const bool intense=action==HealAction::IntenseRune;
    if (!g_cacheValid || MemInt(ADDR_MAGIC_LVL)<(intense ? 1 : 4)) return false;
    const WORD rune=intense ? 3152 : 3160;
    const auto [container,slot]=FindItemInContainers(rune);
    if (container<0) return false;
    static VisibleMap view;
    if (!CaptureVisibleMap(view).empty()) return false;
    const auto& tile=view.Tile(0,0);
    for (DWORD i=0;i<tile.count;++i) {
        const auto& object=tile.objects[i];
        if (object.id==99 && object.data==view.player)
            return UseItemWithDirect(ContainerPos(container,slot),rune,static_cast<BYTE>(slot),
                {static_cast<WORD>(view.x),static_cast<WORD>(view.y),static_cast<BYTE>(view.z)},
                static_cast<WORD>(object.id),static_cast<BYTE>(i));
    }
    return false;
}
static bool FindWaypointUseTarget(const Waypoint& wp, WORD& itemId, BYTE& stackPos, std::string& problem) {
    static VisibleMap view;
    if (!CaptureVisibleMap(view).empty() || view.x != wp.x || view.y != wp.y || view.z != wp.z)
        return false; // Retry on the next consistent map snapshot.
    int dx = wp.targetX - wp.x, dy = wp.targetY - wp.y;
    if (abs(dx) + abs(dy) > 1) { problem = "target is outside the adjacent tiles"; return false; }
    const auto& tile = view.Tile(dx, dy);
    const auto& catalog = TileCatalog();
    if (wp.type != WPT_LADDER) {
        int best = -1;
        for (DWORD i = 0; i < tile.count && tile.count <= 14; ++i) {
            const DWORD id = tile.objects[i].id;
            if (id < 100 || id > 65535) continue;
            auto item = catalog.find(id);
            if (item != catalog.end() && item->second.forceUse) { best = static_cast<int>(i); break; }
            best = static_cast<int>(i);
        }
        if (best < 0) { problem = "no usable object on the selected tile"; return false; }
        itemId = static_cast<WORD>(tile.objects[best].id);
        stackPos = static_cast<BYTE>(best);
        return true;
    }
    std::ostringstream seen;
    for (DWORD i = 0; i < tile.count && tile.count <= 14; ++i) {
        auto item = catalog.find(tile.objects[i].id);
        if (item != catalog.end()) {
            const std::string& name = item->second.name;
            if (name.find("ladder") != std::string::npos || name.find("sewer grate") != std::string::npos) {
                itemId = static_cast<WORD>(item->first);
                stackPos = static_cast<BYTE>(i);
                return true;
            }
            seen << " " << name;
        }
        seen << " [" << tile.objects[i].id << "]";
    }
    problem = "no recognized ladder or sewer grate at (" + std::to_string(wp.targetX) + "," +
              std::to_string(wp.targetY) + "," + std::to_string(wp.z) + "). Tile contents:" + seen.str();
    return false;
}

static std::string InspectTile(int targetX, int targetY, int targetZ, bool worldCoordinates,
                               TileHistory& history) {
    history.changes.clear();
    static VisibleMap view;
    const auto error = CaptureVisibleMap(view);
    if (!error.empty()) return error;
    const auto x = view.x, y = view.y, z = view.z, player = view.player;
    const int ax = view.ax, ay = view.ay, az = view.az;
    int dx = targetX, dy = targetY;
    if (worldCoordinates) {
        if (targetX <= 0 || targetX > 65535 || targetY <= 0 || targetY > 65535 ||
            targetZ < 0 || targetZ > 15) return "Invalid waypoint coordinates.";
        if (targetZ != static_cast<int>(z)) return "Waypoint is on another floor.";
        dx = targetX - static_cast<int>(x);
        dy = targetY - static_cast<int>(y);
        if (abs(dx) > MAP_TILES_W / 2 || abs(dy) > MAP_TILES_H / 2)
            return "Waypoint is outside the visible map.";
    }
    const int tx = (ax + dx + 18) % 18;
    const int ty = (ay + dy + 14) % 14;
    const auto& tile = view.Tile(dx, dy);
    if (tile.count > 14) return "Tile count exceeds the published 14-object layout.";
    std::ostringstream out;
    out << "World tile (candidate): " << static_cast<int>(x) + dx << ", "
        << static_cast<int>(y) + dy << ", " << z << "\nMap indices: "
        << tx << ", " << ty << ", " << az << "\nObjects: " << tile.count;
    const auto& catalog = TileCatalog();
    TileContents contents;
    for (DWORD i = 0; i < tile.count; ++i) {
        const auto& object = tile.objects[i];
        std::string name;
        DWORD quantity = 1;
        if (object.id == 99) {
            name = "Unknown creature";
            for (int slot = 0; slot < MAX_SLOTS; ++slot) {
                Creature creature{};
                if (ReadCreature(slot, creature) && creature.id == object.data && creature.name[0]) {
                    name = creature.name;
                    break;
                }
            }
            if (object.data == player) name += " (you)";
            name += " [" + std::to_string(object.data) + "]";
        } else {
            auto item = catalog.find(object.id);
            name = item != catalog.end() && !item->second.name.empty() ? item->second.name : "Unknown item";
            if (item != catalog.end() && item->second.stackable) quantity = object.data;
        }
        auto& entry = contents[{object.id, object.id == 99 ? object.data : 0}];
        entry.label = name + " (ID " + std::to_string(object.id) + ")";
        entry.quantity += quantity;
        out << "\n[" << i << "] " << entry.label << "  data " << object.data
            << "  extra " << object.extra;
        if (i == 0) out << "  (ground candidate)";
    }
    history.Update(static_cast<int>(x) + dx, static_cast<int>(y) + dy, z, player, std::move(contents));
    return out.str();
}

struct TileAssessment {
    TileAccess access;
    const char* reason;
    DWORD id;
};

static TileAssessment AssessTile(const MapProbeTile& tile, DWORD player) {
    if (!tile.count || tile.count > 14) return {TileAccess::Unknown, "Empty or invalid stack", 0};
    const auto& catalog = TileCatalog();
    bool ground = false;
    DWORD unknown = 0, occupied = 0, caution = 0;
    int heightItems = 0;
    DWORD hazard = 0;
    bool missing = false;
    for (DWORD i = 0; i < tile.count; ++i) {
        const auto& object = tile.objects[i];
        if (object.id == 99) {
            if (object.data != player) occupied = object.data;
            continue;
        }
        auto it = catalog.find(object.id);
        if (it == catalog.end()) { missing = true; unknown = object.id; continue; }
        const auto& item = it->second;
        if (item.magicField && !item.damageType.empty()) hazard = object.id;
        if (item.unpass) return {TileAccess::Blocked, "Unpass flag", object.id};
        // Count physical objects above the ground, independent of type and pile quantity.
        if (item.addsHeight && !item.ground && ++heightItems >= 2)
            return {TileAccess::Blocked, "Stacked height: two or more Height items", object.id};
        ground |= item.ground;
        if (item.avoid || item.collisionEvent) caution = object.id;
    }
    if (hazard) return {TileAccess::Hazard, "Damaging field: avoid", hazard};
    if (occupied) return {TileAccess::Occupied, "Creature on tile", occupied};
    if (missing) return {TileAccess::Unknown, "Unrecognized object", unknown};
    if (!ground) return {TileAccess::Unknown, "No recognized ground", 0};
    if (caution) return {TileAccess::Caution, "Avoid or CollisionEvent flag", caution};
    return {TileAccess::LikelyWalkable, "Ground present; no blocking flag", 0};
}

static RouteGrid BuildRouteGrid(const VisibleMap& view) {
    RouteGrid grid;
    for (int i = 0; i < RouteCells; ++i) {
        const int dx = i % MAP_TILES_W - MAP_TILES_W / 2;
        const int dy = i / MAP_TILES_W - MAP_TILES_H / 2;
        grid[i] = AssessTile(view.Tile(dx, dy), view.player).access;
    }
    return grid;
}

static TrainSpot ChooseTrainingAnchor(const RouteGrid& grid,int goal,int px,int py,const TrainSpot& anchor) {
    if (!FindPreviewRoute(grid,goal).empty()) return anchor;
    const auto path=FindPreviewRoute(grid,goal,1);
    if (path.empty()) return anchor;
    const int cell=path.back();
    return {px+cell%MAP_TILES_W-MAP_TILES_W/2, py+cell/MAP_TILES_W-MAP_TILES_H/2, anchor.z,true};
}
static TrainSpot ResolveTrainingAnchor(int px,int py,const TrainSpot& anchor) {
    const int dx=anchor.x-px,dy=anchor.y-py;
    if ((!dx && !dy) || abs(dx)>MAP_TILES_W/2 || abs(dy)>MAP_TILES_H/2) return anchor;
    static VisibleMap view;
    if (!CaptureVisibleMap(view).empty() || view.x!=px || view.y!=py || view.z!=anchor.z) return anchor;
    const auto grid = BuildRouteGrid(view);
    return ChooseTrainingAnchor(grid,RouteStart+dy*MAP_TILES_W+dx,px,py,anchor);
}
// A fleeing creature can move between the combat scan and the movement tick.
static int VisibleTargetCell(const VisibleMap& view, DWORD id, int dx, int dy) {
    auto contains = [&](int x, int y) {
        const auto& tile = view.Tile(x, y);
        return tile.count <= 14 && std::any_of(tile.objects, tile.objects + tile.count,
            [&](const auto& object) { return object.id == 99 && object.data == id; });
    };
    if (abs(dx) <= MAP_TILES_W/2 && abs(dy) <= MAP_TILES_H/2 && contains(dx, dy))
        return RouteStart + dy*MAP_TILES_W + dx;
    for (int cell = 0; cell < RouteCells; ++cell)
        if (contains(cell % MAP_TILES_W - MAP_TILES_W/2, cell / MAP_TILES_W - MAP_TILES_H/2)) return cell;
    return -1;
}

static bool CanApproachTarget(int px,int py,int pz,int x,int y,DWORD creatureId) {
    const int dx=x-px,dy=y-py;
    if (abs(dx)>MAP_TILES_W/2 || abs(dy)>MAP_TILES_H/2) return false;
    static VisibleMap view;
    static ULONGLONG captured=0;
    static bool valid=false;
    static std::optional<Knightmare::Routing::ReachableCells> reachable;
    const auto now=GetTickCount64();
    if (!captured || now-captured>=250 || (valid && (view.x!=px || view.y!=py || view.z!=pz))) {
        captured=now;
        valid=CaptureVisibleMap(view).empty() && view.x==px && view.y==py && view.z==pz;
        reachable.reset();
    }
    if (!valid) return false;
    int cell = RouteStart + dy*MAP_TILES_W + dx;
    if (creatureId == g_lastTargetID) {
        cell = VisibleTargetCell(view, creatureId, dx, dy);
        if (cell < 0) return false;
    } else {
        const auto& tile = view.Tile(dx,dy);
        if (tile.count > 14 || std::none_of(tile.objects, tile.objects + tile.count,
            [&](const auto& object) { return object.id == 99 && object.data == creatureId; })) return false;
    }
    if (abs(cell % MAP_TILES_W - MAP_TILES_W/2) <= 1 && abs(cell / MAP_TILES_W - MAP_TILES_H/2) <= 1) return true;
    if (!reachable) reachable = Knightmare::Routing::FindReachableCells(BuildRouteGrid(view));
    return Knightmare::Routing::CanReachAdjacent(*reachable, cell);
}
static bool QueueRouteStep(int next) {
    switch (next - RouteStart) {
    case -MAP_TILES_W: return QueueWalk(0);
    case MAP_TILES_W: return QueueWalk(1);
    case -1: return QueueWalk(2);
    case 1: return QueueWalk(3);
    default: return false;
    }
}

static bool CorpseOnTile(DWORD id, int x, int y, int z) {
    static VisibleMap view;
    if (!CaptureVisibleMap(view).empty() || view.z != z) return false;
    const int dx=x-int(view.x), dy=y-int(view.y);
    if (abs(dx)>7 || abs(dy)>5) return false;
    const auto& tile = view.Tile(dx,dy);
    return tile.count <= 14 && std::any_of(tile.objects, tile.objects+tile.count,
        [id](const auto& object){ return object.id == id; });
}

static bool ApproachCorpse(int px,int py,int pz,const PendingCorpse& body) {
    const int dx=body.x-px, dy=body.y-py;
    if (abs(dx)>7 || abs(dy)>5) return false;
    static VisibleMap view;
    if (!CaptureVisibleMap(view).empty() || view.player!=sessionPlayer || view.x!=px || view.y!=py || view.z!=pz) return false;
    const auto path = FindPreviewRoute(BuildRouteGrid(view), RouteStart+dx+dy*MAP_TILES_W, OpenRange(body));
    return path.size()>1 && QueueRouteStep(path[1]);
}

static std::vector<int> PlanPursuit(int px,int py,int pz) {
    const int dx=g_lastTargetSavedX-px,dy=g_lastTargetSavedY-py;
    static VisibleMap view;
    if (!CaptureVisibleMap(view).empty() || view.player!=sessionPlayer || view.x!=px || view.y!=py || view.z!=pz) return {};
    const int cell = VisibleTargetCell(view, g_lastTargetID, dx, dy);
    if (cell < 0) return {};
    return FindPreviewRoute(BuildRouteGrid(view), cell, 1);
}

// Remember observed tiles for this leg so an obstacle can be followed around
// its far side, even when that requires walking away from the destination.
struct WaypointSurvey {
    using Point = std::pair<int,int>;
    std::map<Point, TileAccess> tiles;
    DWORD player = 0;
    int floor = -1;
    Point destination{};

    int nextStep(const RouteGrid& grid, Point from, const Waypoint& wp, DWORD id) {
        const Point target{wp.x, wp.y};
        if (destination != target || floor != wp.z || player != id) {
            tiles.clear();
            destination = target;
            floor = wp.z;
            player = id;
        }
        for (int i = 0; i < RouteCells; ++i)
            tiles[{from.first + i % MAP_TILES_W - MAP_TILES_W / 2,
                   from.second + i / MAP_TILES_W - MAP_TILES_H / 2}] = grid[i];

        const int dx = wp.x - from.first, dy = wp.y - from.second;
        const int radius = ArrivalRadius(wp);
        if (abs(dx) <= MAP_TILES_W/2 && abs(dy) <= MAP_TILES_H/2) {
            const int goal = RouteStart + dy * MAP_TILES_W + dx;
            const auto path = FindPreviewRoute(grid, goal, radius);
            if (!path.empty()) return path.size() > 1 ? path[1] : RouteStart;
            if (!radius && !Knightmare::Routing::CanEnter(grid[goal]))
                return -1;
        }

        auto distance = [&](Point p) {
            return std::max(0, abs(p.first - wp.x) - radius) + std::max(0, abs(p.second - wp.y) - radius);
        };
        using Visit = std::tuple<int,int,Point,int>; // estimated cost, cost so far, position, first step
        std::priority_queue<Visit, std::vector<Visit>, std::greater<Visit>> pending;
        std::map<Point,int> costs{{from,0}};
        pending.emplace(distance(from),0,from,RouteStart);
        const bool targetKnown = tiles.count(target) != 0;
        int frontierStep = -1;
        while (!pending.empty()) {
            const auto [estimate,cost,p,first] = pending.top();
            pending.pop();
            if (cost != costs[p]) continue;
            if (!distance(p)) return first;
            constexpr int directions[][2] = {{0,-1},{1,0},{0,1},{-1,0}};
            for (const auto& d : directions) {
                Point next{p.first + d[0], p.second + d[1]};
                if (next.first < 0 || next.first > 65535 || next.second < 0 || next.second > 65535) continue;
                const auto tile = tiles.find(next);
                if (tile == tiles.end()) {
                    if (frontierStep < 0 && first != RouteStart) frontierStep = first;
                    if (!targetKnown && frontierStep >= 0) return frontierStep;
                    continue;
                }
                if (!Knightmare::Routing::CanEnter(tile->second)) continue;
                int nextCost = cost + 1 + (tile->second == TileAccess::Caution ? RouteCells : 0);
                auto old = costs.find(next);
                if (old != costs.end() && old->second <= nextCost) continue;
                costs[next] = nextCost;
                int step = p == from ? RouteStart + d[0] + d[1] * MAP_TILES_W : first;
                pending.emplace(nextCost + distance(next), nextCost, next, step);
            }
        }
        return frontierStep;
    }
};

static RouteStep StepToVisibleWaypoint(const Waypoint& wp, int px, int py) {
    static VisibleMap view;
    if (!CaptureVisibleMap(view).empty() || view.x != px || view.y != py || view.z != wp.z) return RouteStep::Unavailable;
    const auto grid = BuildRouteGrid(view);
    static WaypointSurvey survey;
    const int next = survey.nextStep(grid, {px,py}, wp, view.player);
    if (next < 0) return RouteStep::NoPath;
    if (!QueueRouteStep(next)) return RouteStep::Unavailable;
    const bool final = px + next % MAP_TILES_W - MAP_TILES_W/2 == wp.x &&
                       py + next / MAP_TILES_W - MAP_TILES_H/2 == wp.y;
    return final ? RouteStep::QueuedToGoal : RouteStep::Queued;
}

static void DrawWalkabilityGrid(const Waypoint* waypoint = nullptr) {
    static VisibleMap view;
    static std::string error;
    static ULONGLONG lastScan = 0;
    static ULONGLONG stepStarted = 0;
    static int expectedX, expectedY, expectedZ;
    static DWORD expectedPlayer;
    static const char* stepStatus = "";
    const auto now = GetTickCount64();
    bool requestStep = false;
    if (waypoint) {
        ImGui::BeginDisabled(stepStarted != 0 || Paused());
        requestStep = ImGui::Button("Take next step");
        ImGui::EndDisabled();
    }
    if (requestStep || !lastScan || now - lastScan >= 250) {
        error = CaptureVisibleMap(view);
        lastScan = now;
    }
    if (stepStarted) {
        if (error.empty() && view.player == expectedPlayer && view.x == expectedX &&
            view.y == expectedY && view.z == expectedZ) {
            stepStatus = "Step confirmed.";
            stepStarted = 0;
        } else if (now - stepStarted >= 2000) {
            stepStatus = "Step timed out. Expected position was not observed.";
            stepStarted = 0;
        }
    }
    if (requestStep) stepStatus = "";
    if (waypoint && *stepStatus) ImGui::TextWrapped("%s", stepStatus);
    if (!error.empty()) { ImGui::TextWrapped("%s", error.c_str()); return; }
    ImGui::TextWrapped("North up. @ player   . likely walkable   # blocked   ! caution   H damaging field   C occupied   ? unknown");
    const float size = std::min(24.f, ImGui::GetContentRegionAvail().x / MAP_TILES_W);
    if (size < 1.f) return;
    const auto origin = ImGui::GetCursorScreenPos();
    ImGui::InvisibleButton("Visible map tiles", {size * MAP_TILES_W, size * MAP_TILES_H});
    const auto mouse = ImGui::GetMousePos();
    const bool hovered = ImGui::IsItemHovered();
    auto* draw = ImGui::GetWindowDrawList();
    RouteGrid grid{};
    static constexpr ImU32 colors[] = {IM_COL32(67,72,80,255), IM_COL32(29,99,64,255),
        IM_COL32(132,89,20,255), IM_COL32(55,80,142,255), IM_COL32(130,45,45,255), IM_COL32(150,51,137,255)};
    for (int row = 0; row < MAP_TILES_H; ++row) {
        for (int col = 0; col < MAP_TILES_W; ++col) {
            const int dx = col - MAP_TILES_W / 2, dy = row - MAP_TILES_H / 2;
            auto result = AssessTile(view.Tile(dx, dy), view.player);
            grid[row * MAP_TILES_W + col] = result.access;
            int state = static_cast<int>(result.access);
            ImVec2 p{origin.x + col * size, origin.y + row * size};
            draw->AddRectFilled(p, {p.x + size - 1, p.y + size - 1}, colors[state]);
            char symbol[] = {(!dx && !dy) ? '@' : "?.!C#H"[state], 0};
            draw->AddText(p, IM_COL32_WHITE, symbol);
            if (hovered && mouse.x >= p.x && mouse.x < p.x + size && mouse.y >= p.y && mouse.y < p.y + size) {
                ImGui::BeginTooltip();
                ImGui::Text("Tile %d, %d, %lu", static_cast<int>(view.x) + dx, static_cast<int>(view.y) + dy, view.z);
                ImGui::TextUnformatted(result.reason);
                if (result.id) {
                    auto it = TileCatalog().find(result.id);
                    const char* name = result.access != TileAccess::Occupied && it != TileCatalog().end()
                        ? it->second.name.c_str() : "";
                    ImGui::Text("ID %lu %s", result.id, name);
                    if (result.access == TileAccess::Hazard && it != TileCatalog().end())
                        ImGui::Text("Damage type: %s", it->second.damageType.c_str());
                }
                ImGui::EndTooltip();
            }
        }
    }
    if (!waypoint) return;
    if (waypoint->z != static_cast<int>(view.z)) {
        ImGui::TextDisabled("Waypoint is on another floor.");
        return;
    }
    const int px = static_cast<int>(view.x), py = static_cast<int>(view.y);
    if (waypoint->x < px - MAP_TILES_W / 2 || waypoint->x > px + MAP_TILES_W / 2 ||
        waypoint->y < py - MAP_TILES_H / 2 || waypoint->y > py + MAP_TILES_H / 2) {
        ImGui::TextWrapped("Destination is off-screen. The walker explores reachable tiles toward this waypoint.");
        if (requestStep) {
            static WaypointSurvey manualSurvey;
            const int next = manualSurvey.nextStep(grid, {px,py}, *waypoint, view.player);
            if (next >= 0 && QueueRouteStep(next)) {
                expectedX = px + next % MAP_TILES_W - MAP_TILES_W/2;
                expectedY = py + next / MAP_TILES_W - MAP_TILES_H/2;
                expectedZ = view.z;
                expectedPlayer = view.player;
                stepStarted = now;
                stepStatus = "Step requested. Waiting for position update.";
            } else stepStatus = "No exploration step available.";
        }
        return;
    }
    const int goal = RouteStart + (waypoint->y - py) * MAP_TILES_W + waypoint->x - px;
    auto center = [&](int cell) -> ImVec2 {
        return {origin.x + (cell % MAP_TILES_W + 0.5f) * size,
                origin.y + (cell / MAP_TILES_W + 0.5f) * size};
    };
    const auto path = FindPreviewRoute(grid, goal, ArrivalRadius(*waypoint));
    constexpr ImU32 routeColor = IM_COL32(255, 238, 130, 255);
    draw->AddCircle(center(goal), size * 0.36f, routeColor, 12, 2.f);
    if (path.empty()) {
        ImGui::TextDisabled("No route inside the visible map.");
        return;
    }
    int cautionCount = 0;
    for (size_t i = 1; i < path.size(); ++i) {
        draw->AddLine(center(path[i-1]), center(path[i]), routeColor, 2.f);
        if (grid[path[i]] == TileAccess::Caution) ++cautionCount;
    }
    ImGui::Text("Steps: %d   Caution tiles: %d", static_cast<int>(path.size()) - 1, cautionCount);
    if (requestStep && path.size() == 1) stepStatus = "Already at the waypoint.";
    if (requestStep && path.size() > 1) {
        const int next = path[1];
        if (QueueRouteStep(next)) {
            expectedX = px + next % MAP_TILES_W - MAP_TILES_W / 2;
            expectedY = py + next / MAP_TILES_W - MAP_TILES_H / 2;
            expectedZ = view.z;
            expectedPlayer = view.player;
            stepStarted = now;
            stepStatus = "Step requested. Waiting for position update.";
        } else {
            stepStatus = "Could not queue the movement key.";
        }
    }
}

static std::string FormatAddressReadings() {
    const auto base = reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr));
    std::ostringstream report;
    report << "7.72 address readings (raw 32-bit values)\n";
    auto append = [&](const char* label, uintptr_t address) {
        DWORD value = 0;
        char line[128];
        if (address && MemR(address, &value, sizeof(value)))
            snprintf(line, sizeof(line), "%-28s  %08lX   %lu (0x%08lX)\n",
                     label, static_cast<unsigned long>(address), value, value);
        else
            snprintf(line, sizeof(line), "%-28s  %08lX   unreadable\n",
                     label, static_cast<unsigned long>(address));
        report << line;
    };
    auto field = [&](const char* label, uintptr_t preferredAddress) {
        append(label, base ? base + (preferredAddress - Tibia772::PreferredImageBase) : 0);
    };
    report << "\nPlayer\n";
    field("Player ID", Tibia772::PlayerId);
    field("Experience", Tibia772::Experience);
    field("Health", Tibia772::Health);
    field("Maximum health", Tibia772::MaxHealth);
    field("Mana", Tibia772::Mana);
    field("Maximum mana", Tibia772::MaxMana);
    field("Level", Tibia772::Level);
    field("Level progress", Tibia772::LevelPercent);
    field("Magic level", Tibia772::MagicLevel);
    field("Magic progress (published)", Tibia772::MagicLevelPercent);
    append("Magic progress (overlay)", ADDR_MAGIC_PCT);
    field("Soul", Tibia772::Soul);
    field("Capacity", Tibia772::Capacity);
    field("Player X", Tibia772::PlayerX);
    field("Player Y", Tibia772::PlayerY);
    field("Player Z", Tibia772::PlayerZ);
    field("Status icons", Tibia772::StatusIcons);
    report << "\nEquipment\n";
    field("Head", Tibia772::Head);
    field("Necklace", Tibia772::Necklace);
    field("Backpack", Tibia772::Backpack);
    field("Armor", Tibia772::Armor);
    field("Right hand", Tibia772::RightHand);
    field("Left hand", Tibia772::LeftHand);
    field("Legs", Tibia772::Legs);
    field("Feet", Tibia772::Feet);
    field("Ring", Tibia772::Ring);
    field("Ammo", Tibia772::Ammo);
    field("Right-hand count", Tibia772::RightHandCount);
    field("Left-hand count", Tibia772::LeftHandCount);
    field("Ammo count", Tibia772::AmmoCount);
    report << "\nTables and client state\n";
    field("Container 0 open flag", Tibia772::OpenContainers);
    field("Battle-list entry 0 ID", Tibia772::BattleList);
    field("VIP list (first DWORD)", Tibia772::VipList);
    field("Skill levels (first entry)", Tibia772::SkillLevels);
    field("Skill progress (first entry)", Tibia772::SkillPercents);
    field("Map pointer", Tibia772::MapPointer);
    field("Connection status", Tibia772::ConnectionStatus);
    return report.str();
}

#include "Interface.h"

static void DrawRouteOverview(int floor) {
    struct Stop { int x, y, step; };
    std::vector<Stop> stops;
    int total, active;
    {
        std::lock_guard<std::mutex> lock(g_wpMtx);
        total = static_cast<int>(g_waypoints.size());
        active = g_currentWaypoint;
        for (int i = 0; i < total; ++i) {
            const auto& wp = g_waypoints[i];
            if (wp.z == floor && wp.type != WPT_SCRIPT && wp.type != WPT_LABEL)
                stops.push_back({wp.x, wp.y, i});
        }
    }
    const auto p = ImGui::GetCursorScreenPos();
    const float w = ImGui::GetContentRegionAvail().x, h = 178;
    auto* draw = ImGui::GetWindowDrawList();
    const ImU32 ink = Interface::gold, secondary = Interface::muted;
    Interface::Panel(draw,p,{p.x+w,p.y+h},Interface::ColorRgb(0x343932),Interface::brass);
    const float left = p.x+w*.43f, right = p.x+w-24, top=p.y+24, bottom=p.y+h-24;
    for (float x=left; x<=right; x+=14)
        for (float y=top; y<=bottom; y+=14)
            draw->AddCircleFilled({x,y},1,Interface::ColorRgb(0x69705a));
    auto label = [&](float dy, float size, const char* value, ImU32 color) {
        draw->AddText(Interface::heading ? Interface::heading : ImGui::GetFont(),size,
                      {p.x+18,p.y+dy},color,value);
    };
    label(15,15,"Waypoints",secondary);
    label(40,55,std::to_string(total).c_str(),ink);
    std::string floorLabel="Floor "+std::to_string(floor);
    label(108,16,floorLabel.c_str(),ink);
    std::string status = g_cavebot && total ? "Walking to "+std::to_string(active+1) : "Walker idle";
    label(132,14,status.c_str(),secondary);
    if (!stops.empty()) {
        int xmin=stops.front().x, xmax=xmin, ymin=stops.front().y, ymax=ymin;
        for (const auto& stop : stops) {
            xmin=std::min(xmin,stop.x); xmax=std::max(xmax,stop.x);
            ymin=std::min(ymin,stop.y); ymax=std::max(ymax,stop.y);
        }
        float scale=std::min((right-left-24)/std::max(1,xmax-xmin),
                             (bottom-top-24)/std::max(1,ymax-ymin));
        ImVec2 prev{};
        int previousStep=-2;
        for (const auto& stop : stops) {
            ImVec2 pos{(left+right)/2+(stop.x-(xmin+xmax)*.5f)*scale,
                       (top+bottom)/2+(stop.y-(ymin+ymax)*.5f)*scale};
            if (stop.step == previousStep+1) draw->AddLine(prev,pos,ink,2.5f);
            draw->AddCircleFilled(pos,5,ink);
            if (stop.step==active) draw->AddCircle(pos,9,ink,0,1.5f);
            prev=pos; previousStep=stop.step;
        }
    } else {
        const char* empty = "No stops on this floor";
        draw->AddText({left+3,(top+bottom)/2},secondary,empty);
    }
    ImGui::Dummy({w,h});
}
static void ListInsertionTarget(const char* type,int row,int& from,int& to,int* preview=nullptr) {
    if (!ImGui::BeginDragDropTarget()) return;
    const auto* payload=ImGui::AcceptDragDropPayload(type,ImGuiDragDropFlags_AcceptBeforeDelivery|ImGuiDragDropFlags_AcceptNoDrawDefaultRect);
    if (payload && payload->DataSize==sizeof(int)) {
        const int source=*static_cast<const int*>(payload->Data);
        const auto lo=ImGui::GetItemRectMin(), hi=ImGui::GetItemRectMax();
        const bool after=ImGui::GetMousePos().y>=(lo.y+hi.y)*.5f;
        const int gap=row+int(after), dest=gap-int(source<gap);
        if (preview) *preview=dest;
        if (dest!=source) {
            const float y=after ? hi.y-2 : lo.y+2;
            auto* d=ImGui::GetForegroundDrawList();
            auto* parent=ImGui::GetWindowDrawList();
            d->PushClipRect(parent->GetClipRectMin(),parent->GetClipRectMax(),true);
            d->AddLine({lo.x+7,y},{hi.x-7,y},Interface::gold,2);
            Interface::Diamond(d,{lo.x+7,y},3,Interface::gold);
            Interface::Diamond(d,{hi.x-7,y},3,Interface::gold);
            d->PopClipRect();
            if (payload->IsDelivery()) { from=source; to=dest; }
        }
    }
    ImGui::EndDragDropTarget();
}
static void DrawWaypointList() {
    const bool cb = g_cavebot;
    static int s_selectedWaypoint = -1;

    Waypoint selected{};
    bool hasSelection = false;
    int count = 0;
    {
        std::lock_guard<std::mutex> lock(g_wpMtx);
        count = static_cast<int>(g_waypoints.size());
        if (s_selectedWaypoint >= count) s_selectedWaypoint = -1;
        if (count == 0) ImGui::TextWrapped("Record your first waypoint to start a route.");
        else {
            const float h = 48.f;
            const float spacing = ImGui::GetStyle().ItemSpacing.y;
            ImGui::BeginChild("Route sequence", {0, std::min(count,4)*(h+spacing)});
            const auto* drag=ImGui::GetDragDropPayload();
            if (drag && drag->IsDataType("KM_WAYPOINT") && ImGui::IsWindowHovered(ImGuiHoveredFlags_AllowWhenBlockedByActiveItem)) {
                const float mouseY=ImGui::GetMousePos().y;
                const auto* draw=ImGui::GetWindowDrawList();
                const float top=std::clamp((draw->GetClipRectMin().y+20-mouseY)/20.f,0.f,1.f);
                const float bottom=std::clamp((mouseY-draw->GetClipRectMax().y+20)/20.f,0.f,1.f);
                if (top!=bottom)
                    ImGui::SetScrollY(std::clamp(ImGui::GetScrollY()+(bottom-top)*320.f*ImGui::GetIO().DeltaTime,0.f,ImGui::GetScrollMaxY()));
            }
            int dragged=-1, destination=-1;
            ImGuiListClipper clipper;
            clipper.Begin(count,h+spacing);
            while (clipper.Step()) {
                for (int i=clipper.DisplayStart; i<clipper.DisplayEnd; ++i) {
                    const auto& wp = g_waypoints[i];
                    ImGui::PushID(i);
                    const auto p = ImGui::GetCursorScreenPos();
                    const float w = ImGui::GetContentRegionAvail().x;
                    if (ImGui::InvisibleButton("Select waypoint",{w,h},ImGuiButtonFlags_EnableNav)) s_selectedWaypoint=i;
                    auto* d=ImGui::GetWindowDrawList();
                    const bool selectedRow=s_selectedWaypoint==i;
                    const ImU32 row=Interface::Blend(selectedRow ? Interface::wine : Interface::stone,Interface::raised,Interface::Hover());
                    Interface::Panel(d,p,{p.x+w,p.y+h},row,selectedRow ? Interface::brass : Interface::edge);
                    for (int y=-1;y<=1;++y) for (int x=0;x<2;++x)
                        d->AddCircleFilled({p.x+w-16+x*4.f,p.y+24+y*4.f},1.2f,Interface::muted);
                    const auto number=std::to_string(i+1);
                    const auto numberSize=ImGui::CalcTextSize(number.c_str());
                    d->AddCircleFilled({p.x+25,p.y+24},14,Interface::deep);
                    d->AddText({p.x+25-numberSize.x/2,p.y+24-numberSize.y/2},Interface::ivory,number.c_str());
                    d->AddText({p.x+52,p.y+5},Interface::ivory,GetWpTypeName(wp.type));
                    std::string detail;
                    if (wp.type==WPT_LABEL || wp.type==WPT_SCRIPT) detail=wp.text;
                    else {
                        detail=std::to_string(wp.x)+", "+std::to_string(wp.y)+"  /  Floor "+std::to_string(wp.z);
                        if (wp.type==WPT_WAIT) detail+="  /  "+std::to_string(wp.radius)+" ms";
                        else if (wp.type==WPT_NODE) detail+="  /  Within 1 tile";
                        else if (wp.type!=WPT_STAND) detail+="  /  Target "+std::to_string(wp.targetX)+", "+std::to_string(wp.targetY);
                    }
                    d->PushClipRect(p,{p.x+w-8,p.y+h},true);
                    d->AddText({p.x+52,p.y+25},Interface::muted,detail.c_str());
                    d->PopClipRect();
                    if (i==g_currentWaypoint) d->AddText({p.x+w-75,p.y+4},Interface::gold,"Current");
                    if (ImGui::BeginDragDropSource()) {
                        ImGui::SetDragDropPayload("KM_WAYPOINT",&i,sizeof(i));
                        ImGui::Text("%d. %s",i+1,GetWpTypeName(wp.type));
                        ImGui::TextDisabled("%s",detail.c_str());
                        ImGui::EndDragDropSource();
                    }
                    ListInsertionTarget("KM_WAYPOINT",i,dragged,destination);
                    if (ImGui::BeginPopupContextItem("Waypoint actions")) {
                        if (ImGui::MenuItem("Set as current waypoint")) {
                            for (auto& entry:g_waypoints) {
                                entry.awaitingFloor=false;
                                entry.finalStepAt=0;
                                entry.ladderAttempts=0;
                            }
                            s_selectedWaypoint=g_currentWaypoint=i;
                            waypointRedirected=true;
                            Log(Area::Walker, "Current waypoint set to %d.",i+1);
                        }
                        ImGui::EndPopup();
                    }
                    ImGui::PopID();
                }
            }
            if (dragged>=0 && dragged<count && destination>=0 && destination<count) {
                ReorderWaypoint(dragged,destination);
                s_selectedWaypoint=destination;
            }            ImGui::EndChild();
        }
        hasSelection=s_selectedWaypoint>=0 && s_selectedWaypoint<count;
        if (hasSelection && g_waypoints[s_selectedWaypoint].type==WPT_WAIT) {
            ImGui::PushID(s_selectedWaypoint);
            int duration=g_waypoints[s_selectedWaypoint].radius;
            ImGui::SetNextItemWidth(180);
            if (ImGui::InputInt("Duration (ms)",&duration,0))
                g_waypoints[s_selectedWaypoint].radius=std::max(0,duration);
            ImGui::PopID();
        }        if (hasSelection) selected=g_waypoints[s_selectedWaypoint];
    }
    if (count) {
        ImGui::BeginDisabled(!hasSelection || s_selectedWaypoint==0);
        if (ImGui::Button("Move up")) MoveSelectedWaypoint(s_selectedWaypoint,-1);
        ImGui::EndDisabled();
        ImGui::SameLine();
        ImGui::BeginDisabled(!hasSelection || s_selectedWaypoint==count-1);
        if (ImGui::Button("Move down")) MoveSelectedWaypoint(s_selectedWaypoint,1);
        ImGui::EndDisabled();
        ImGui::SameLine();
        ImGui::BeginDisabled(!hasSelection);
        if (ImGui::Button("Remove")) { DeleteSelectedWaypoint(s_selectedWaypoint); hasSelection=false; }
        ImGui::EndDisabled();
        ImGui::SameLine();
        if (ImGui::Button("Clear route")) { ClearWaypoints(); s_selectedWaypoint=-1; hasSelection=false; }
    }
    static std::string preview;
    static TileHistory previewHistory;
    static int lastX = -1, lastY = -1, lastZ = -1;
    if (hasSelection && (selected.type == WPT_SCRIPT || selected.type == WPT_LABEL)) {
        ImGui::TextWrapped("%s", selected.text.c_str());
    } else if (hasSelection) {
        const bool action = selected.type == WPT_ROPE || selected.type == WPT_SHOVEL ||
                            selected.type == WPT_HOLE || selected.type == WPT_LADDER || selected.type == WPT_MACHETE ||
                            selected.type == WPT_USE || selected.type == WPT_TURN;
        const int wx = action ? selected.targetX : selected.x;
        const int wy = action ? selected.targetY : selected.y;
        ImGui::Text("%s: %d, %d, %d", action ? "Action target" : "Waypoint tile", wx, wy, selected.z);
        const bool refresh = ImGui::Button("Refresh tile preview");
        if (refresh || preview.empty() || lastX != wx || lastY != wy || lastZ != selected.z) {
            preview = InspectTile(wx, wy, selected.z, true, previewHistory);
            lastX = wx; lastY = wy; lastZ = selected.z;
        }
        ImGui::TextUnformatted(preview.c_str());
        if (!previewHistory.changes.empty())
            ImGui::TextColored(ImVec4(1, 0.85f, 0.4f, 1), "%s", previewHistory.changes.c_str());
        ImGui::Separator();
        ImGui::Text("Route to waypoint (%d, %d, %d)", selected.x, selected.y, selected.z);
        DrawWalkabilityGrid(&selected);
    } else {
        preview.clear();
        previewHistory = {};
        ImGui::TextDisabled("Select a waypoint to preview its tile.");
    }
}

static const SessionSheet& OverviewSnapshot() {
    static SessionSheet sheet;
    static ULONGLONG refreshAt=0;
    const auto now=GetTickCount64();
    if (now>=refreshAt) {
        std::unique_lock<std::mutex> lock(sessionSheetMutex,std::try_to_lock);
        if (lock.owns_lock()) { sessionSheet.CopyTo(sheet); refreshAt=now+250; }
    }
    return sheet;
}
static void DrawSessionSheet(const SessionSheet& sheet) {
    Interface::Section("Session sheet");
    if (!sheet.player) { ImGui::TextDisabled("Waiting for character data."); return; }
    const long long xp=static_cast<long long>(sheet.current.xp)-sheet.start.xp;
    const auto& totals = sheet.totals;
    ImGui::TextWrapped("XP change  %+lld     Kills  %llu     Items  %llu     Coins  %llu gp",xp,totals.killCount,totals.itemCount,totals.gold);
    if (ImGui::BeginTable("Session breakdown",2,ImGuiTableFlags_SizingStretchSame)) {
        ImGui::TableNextColumn(); ImGui::TextUnformatted("Creatures killed");
        if (!totals.killCount) ImGui::TextDisabled("No kills recorded.");
        for (const auto& [name,count]:totals.kills) ImGui::TextWrapped("%llu x %s",count,name.c_str());
        ImGui::TableNextColumn(); ImGui::TextUnformatted("Loot collected");
        if (!totals.itemCount) ImGui::TextDisabled("No loot recorded.");
        for (const auto& [id,count]:totals.loot) {
            auto it=TileCatalog().find(id);
            if (it!=TileCatalog().end() && !it->second.name.empty()) ImGui::TextWrapped("%llu x %s",count,it->second.name.c_str());
            else ImGui::Text("%llu x Item %u",count,id);
        }
        ImGui::EndTable();
    }
    ImGui::TextUnformatted("Level and skill changes");
    const char* names[]={"Fist Fighting","Club Fighting","Sword Fighting","Axe Fighting","Distance Fighting","Shielding","Fishing","Magic Level","Character Level"};
    bool changed=false;
    for (int i=8;i>=0;--i) {
        const int level=sheet.current.levels[i], pct=sheet.current.percents[i];
        const int levels=level-sheet.start.levels[i], progress=pct-sheet.start.percents[i];
        if (!levels && !progress) continue;
        changed=true;
        if (!levels)
            ImGui::TextWrapped("%s: %s %d%%.",names[i],progress<0?"lost":"gained",std::abs(progress));
        else if (levels>0)
            ImGui::TextWrapped("%s: gained %d level%s, %d%% toward the next level.",names[i],levels,levels==1?"":"s",pct);
        else
            ImGui::TextWrapped("%s: lost %d level%s.",names[i],-levels,levels==-1?"":"s");
    }
    if (!changed) ImGui::TextDisabled("No level or skill changes yet.");
}
static void SetLoggedFlag(std::atomic<bool>& flag, bool enabled, const char* label) {
    if (flag.exchange(enabled) != enabled)
        Log(Area::Controls, "%s %s.", label, enabled ? "enabled" : "disabled");
}
static void SetModuleEnabled(int page,bool enabled) {
    switch (page) {
    case Interface::Combat: trainerEnabledAttack=false; SetLoggedFlag(g_attack,enabled,Interface::pages[page]); break;
    case Interface::Healer: trainerEnabledHealing=false; SetLoggedFlag(g_autoHeal,enabled,Interface::pages[page]); break;
    case Interface::Looter: SetLoggedFlag(g_looterEnabled,enabled,Interface::pages[page]); break;
    case Interface::Walker: SetLoggedFlag(g_cavebot,enabled,Interface::pages[page]); break;
    case Interface::Training:
        if (enabled==g_trainingMode.load()) break;
        if (enabled) {
            trainerEnabledAttack=!g_attack.exchange(true);
            trainerEnabledHealing=!g_autoHeal.exchange(true);
        } else {
            if (trainerEnabledAttack) g_attack=false;
            if (trainerEnabledHealing) g_autoHeal=false;
            trainerEnabledAttack=trainerEnabledHealing=false;
        }
        SetLoggedFlag(g_trainingMode,enabled,Interface::pages[page]);
        if (enabled) {
            const int mode = goalMode.load();
            if (HasSkillGoal(mode)) Log(Area::Trainer, "Skill goal set to %s %d.", goalSkillNames[goalSkill.load()], goalLevel.load());
            if (HasTimeGoal(mode)) Log(Area::Trainer, "Online time goal set to %d minutes.", goalMinutes.load());
            if (mode == EitherGoal) Log(Area::Trainer, "The first goal reached will end training.");
        }
        break;
    }
}
static const char* TrainerSetupNeeded(const TrainingSpots& spots) {
    if (!spots.training.set && !spots.lure.set) return "Set both spots in Trainer";
    if (!spots.training.set) return "Set training spot in Trainer";
    if (!spots.lure.set) return "Set lure spot in Trainer";
    auto valid=[](const TrainSpot& s){return s.x>0 && s.x<65535 && s.y>0 && s.y<65535 && s.z>=0 && s.z<=15;};
    if (!valid(spots.training)) return "Choose a valid training spot";
    if (!valid(spots.lure)) return "Choose a valid lure spot";
    if (spots.training.z!=spots.lure.z) return "Choose tiles on the same floor";
    if (spots.training.x==spots.lure.x && spots.training.y==spots.lure.y) return "Choose two different tiles";
    return nullptr;
}
template<class T>
static bool MovePriorityRow(std::vector<T>& rows,int from,int to) {
    if (from<0 || to<0 || from==to || from>=static_cast<int>(rows.size()) || to>=static_cast<int>(rows.size())) return false;
    auto first=rows.begin();
    if (from<to) std::rotate(first+from,first+from+1,first+to+1);
    else std::rotate(first+to,first+from,first+from+1);
    return true;
}
static void HealingRuleHeader(int row,const HealRule& rule,float width) {
    const char* name=rule.action==HealAction::Spell && rule.spell[0] ? rule.spell : healActions[static_cast<int>(rule.action)];
    const float height=ImGui::GetFrameHeight();
    const auto p=ImGui::GetCursorScreenPos();
    ImGui::InvisibleButton("Reorder healing rule",{width,height});
    auto* d=ImGui::GetWindowDrawList();
    const bool hovered=ImGui::IsItemHovered(), dragging=ImGui::IsItemActive();
    if (hovered || dragging) ImGui::SetMouseCursor(ImGuiMouseCursor_ResizeAll);
    d->AddRectFilled(p,{p.x+width,p.y+height},dragging ? Interface::raised : Interface::stone,3);
    const float cy=p.y+height*.5f;
    for (int x=0;x<2;++x) for (int y=-1;y<=1;++y)
        d->AddCircleFilled({p.x+8+x*4.f,cy+y*4.f},1.15f,hovered || dragging ? Interface::gold : Interface::muted);
    const std::string rank=std::to_string(row+1);
    const float tx=p.x+22, ty=cy-ImGui::GetTextLineHeight()*.5f;
    d->PushClipRect(p,{p.x+width-4,p.y+height},true);
    d->AddText({tx,ty},Interface::gold,rank.c_str());
    d->AddText({tx+ImGui::CalcTextSize(rank.c_str()).x+9,ty},Interface::ivory,name);
    d->PopClipRect();
    if (ImGui::BeginDragDropSource()) {
        ImGui::SetDragDropPayload("HealingRule",&row,sizeof(row));
        ImGui::TextUnformatted(name);
        ImGui::TextDisabled("Priority %d  |  %s %d%s HP",row+1,rule.op==OP_BELOW ? "At or below" : "At or above",
                            rule.value,rule.metric==MET_PERCENT ? "%" : "");
        ImGui::EndDragDropSource();
    } else if (hovered) ImGui::SetItemTooltip("Drag to change healing priority");
}

static void DrawSessionControls(bool compactControls,bool mini=false) {
    const auto now=GetTickCount64();
    static int waypointNumber=0, totalWaypoints=0;
    {
        std::unique_lock<std::mutex> lock(g_wpMtx,std::try_to_lock);
        if (lock.owns_lock()) {
            waypointNumber=g_currentWaypoint+1;
            totalWaypoints=static_cast<int>(g_waypoints.size());
        }
    }
    std::string walker="Off";
    if (g_cavebot) {
        if (g_trainingMode) walker="Paused for Trainer";
        else if (g_attack && g_inCombat) walker="Paused for combat";
        else if (!totalWaypoints) walker="Waiting for a route";
        else walker="Waypoint "+std::to_string(waypointNumber)+" of "+std::to_string(totalWaypoints);
    }
    const TrainState phase=s_trainState.load();
    const char* setup=TrainerSetupNeeded(ReadTrainingSpots());
    std::string trainer=g_trainingMode ? TrainStateName(phase) : (setup ? setup : "Off");
    if (g_trainingMode) {
        ULONGLONG deadline=0;
        if (phase==TS_WAITING_RESPAWN) { trainer="Respawn"; deadline=s_trainRespawnEnd.load(); }
        else if (phase==TS_WAITING_AT_LURE) { trainer="At lure spot"; deadline=s_trainLureEnd.load(); }
        else if (phase==TS_AT_ANCHOR) {
            trainer=trainingBesideAnchor ? "Beside training spot" : "At training spot";
            deadline=missingTargetDeadline.load();
        }
        if (deadline>now) trainer+=" - "+std::to_string((deadline-now+999)/1000)+"s";
    }
    if (logoutOwner) trainer=TrainingLogoutStatus();
    const auto healed=g_lastHeal.load(),looted=g_lastLoot.load();
    const int utilities=int(g_eat.load())+int(g_mana.load())+int(g_light.load())+int(g_idle.load())+int(maintainHaste.load());
    const std::string utilityStatus=std::to_string(utilities)+" of 5 enabled";
    const char* status[]={
        !g_attack ? "Off" : g_inCombat ? "Engaged" : "Seeking target",
        !g_looterEnabled ? "Off" : looted && now-looted<2000 ? "Loot collected" : "Monitoring loot",
        !g_autoHeal ? "Off" : healed && now-healed<2000 ? "Heal requested" : "Monitoring health",
        utilityStatus.c_str(),walker.c_str(),trainer.c_str()
    };
    const bool active[]={g_attack.load(),g_looterEnabled.load(),g_autoHeal.load(),utilities>0,g_cavebot.load(),g_trainingMode.load()};
    for (int i=Interface::Combat;i<=Interface::Training;++i) {
        ImGui::PushID(i);
        const bool needsSpots=i==Interface::Training && !active[i] && setup;
        ImGui::BeginDisabled(needsSpots);
        const bool pressed=Interface::ModuleCard(i,status[i],compactControls,active[i],needsSpots,mini);
        ImGui::EndDisabled();
        if (needsSpots && ImGui::IsItemHovered(ImGuiHoveredFlags_AllowWhenDisabled))
            ImGui::SetTooltip("%s",setup);
        if (i==Interface::Misc) {
            if (pressed) ImGui::OpenPopup("Utilities switches");
            if (ImGui::BeginPopup("Utilities switches")) {
                const char* labels[]={"Auto-eat","Mana trainer","Light","Anti-idle","Maintain haste"};
                std::atomic<bool>* flags[]={&g_eat,&g_mana,&g_light,&g_idle,&maintainHaste};

                for (int j=0;j<IM_ARRAYSIZE(flags);++j) {
                    bool value=flags[j]->load();
                    if (ImGui::MenuItem(labels[j],nullptr,value)) SetLoggedFlag(*flags[j],!value,labels[j]);
                }

                ImGui::EndPopup();
            }
        } else if (pressed) {
            SetModuleEnabled(i,!active[i]);
        }
        ImGui::PopID();
    }
}
static RECT titleDragArea{};
static bool miniWindow=false;
static bool sessionMonitor=false;
static WINDOWPLACEMENT fullPlacement{sizeof(WINDOWPLACEMENT)};

static int CompactMonitorHeight() {
    const int mode = goalMode.load();
    const int rows = mode == NoGoal ? 0 : g_trainingMode
        ? int(HasSkillGoal(mode)) + int(HasTimeGoal(mode)) : 1;
    return 201 + 22 * rows;
}
static int compactMonitorHeight = 0;
static void OpenCompactView(bool monitor) {
    if (!miniWindow) {
        if (!GetWindowPlacement(g_hMain,&fullPlacement)) return;
        if (IsZoomed(g_hMain)) ShowWindow(g_hMain,SW_RESTORE);
    }
    const int width=monitor ? 360 : 248;
    const int height=monitor ? CompactMonitorHeight() : 348;
    compactMonitorHeight = monitor ? height : 0;
    RECT r{};
    GetWindowRect(g_hMain,&r);
    MONITORINFO screen{sizeof(MONITORINFO)};
    if (GetMonitorInfoW(MonitorFromWindow(g_hMain,MONITOR_DEFAULTTONEAREST),&screen)) {
        r.left=std::clamp(r.left,screen.rcWork.left,std::max(screen.rcWork.left,screen.rcWork.right-width));
        r.top=std::clamp(r.top,screen.rcWork.top,std::max(screen.rcWork.top,screen.rcWork.bottom-height));
    }
    miniWindow=true;
    sessionMonitor=monitor;
    SetWindowPos(g_hMain,nullptr,r.left,r.top,width,height,SWP_NOZORDER|SWP_NOACTIVATE);
}

static void ToggleMiniWindow() {
    if (miniWindow) {
        miniWindow=false;
        sessionMonitor=false;
        SetWindowPlacement(g_hMain,&fullPlacement);
        return;
    }
    OpenCompactView(false);
}

enum class CaptionIcon { Pause, Resume, Minimize, Maximize, Restore, Exit, Monitor, Controls };
static bool CaptionButton(CaptionIcon icon,const char* label,float width) {
    const bool pressed=ImGui::InvisibleButton(label,{width,30},ImGuiButtonFlags_EnableNav);
    auto* draw=ImGui::GetWindowDrawList();
    const ImVec2 lo=ImGui::GetItemRectMin(),hi=ImGui::GetItemRectMax();
    const bool hover=ImGui::IsItemHovered() || ImGui::IsItemFocused();
    if (hover || ImGui::IsItemActive())
        draw->AddRectFilled(lo,hi,icon==CaptionIcon::Exit ? Interface::wine : Interface::raised,3);
    const float x=std::floor((lo.x+hi.x)*.5f),y=std::floor((lo.y+hi.y)*.5f);
    const ImU32 ink=hover ? Interface::ivory : Interface::muted;
    switch (icon) {
    case CaptionIcon::Pause:
        for (float dx : {-4.f, 2.f}) draw->AddRectFilled({x+dx,y-5},{x+dx+2,y+5},ink);
        break;
    case CaptionIcon::Resume:
        draw->AddTriangleFilled({x-4,y-6},{x-4,y+6},{x+5,y},Interface::gold);
        break;
    case CaptionIcon::Monitor:
        for (int i=0;i<3;++i) draw->AddRectFilled({x-6+5.f*i,y+1-3.f*i},{x-3+5.f*i,y+5},ink);
        break;
    case CaptionIcon::Controls:
        for (int i=0;i<2;++i) {
            const float lineY=y-3+6.f*i;
            draw->AddLine({x-6,lineY},{x+6,lineY},ink);
            draw->AddCircleFilled({x-2+5.f*i,lineY},2.2f,ink);
        }
        break;
    case CaptionIcon::Minimize: draw->AddLine({x-5,y},{x+5,y},ink,1.4f); break;
    case CaptionIcon::Maximize: draw->AddRect({x-5,y-5},{x+5,y+5},ink); break;
    case CaptionIcon::Restore:
        draw->AddLine({x-2,y-5},{x+5,y-5},ink);
        draw->AddLine({x+5,y-5},{x+5,y+2},ink);
        draw->AddRect({x-5,y-2},{x+2,y+5},ink); break;
    case CaptionIcon::Exit:
        draw->AddLine({x-5,y-5},{x+5,y+5},ink,1.4f);
        draw->AddLine({x+5,y-5},{x-5,y+5},ink,1.4f); break;
    }
    ImGui::SetItemTooltip("%s",label);
    return pressed;
}

static void DrawTitleBar() {
    const ImVec2 start=ImGui::GetCursorScreenPos();
    const float width=ImGui::GetContentRegionAvail().x;
    if (miniWindow) {
        ImGui::PushFont(Interface::heading,22);
        ImGui::TextColored(ImGui::ColorConvertU32ToFloat4(Interface::gold),Paused() ? "Paused" : "Knightmare");
        ImGui::PopFont();
    } else Interface::Brand();
    const float buttonWidth=miniWindow ? (sessionMonitor ? 32.f : 25.f) : 44.f, gap=1.f;
    const bool mini=miniWindow;
    const int buttons=mini ? 4 : 5;
    const float controlsWidth=buttons*buttonWidth+(buttons-1)*gap;
    ImGui::SameLine();
    const float buttonX=std::max(ImGui::GetCursorScreenPos().x,start.x+width-controlsWidth);
    ImGui::SetCursorScreenPos({buttonX,start.y});
    const bool paused = Paused();
    if (CaptionButton(paused ? CaptionIcon::Resume : CaptionIcon::Pause,
        pauseHotkeyReady ? (paused ? "Resume automation (Pause key)" : "Pause automation (Pause key)")
                         : (paused ? "Resume automation (Pause in this window)" : "Pause automation (Pause in this window)"),buttonWidth)) ToggleMasterPause();
    ImGui::SameLine(0,gap);
    if (CaptionButton(sessionMonitor ? CaptionIcon::Controls : CaptionIcon::Monitor,
        sessionMonitor ? "Show session controls" : "Open session monitor",buttonWidth))
        OpenCompactView(!sessionMonitor);
    ImGui::SameLine(0,gap);
    if (!mini) {
        if (CaptionButton(CaptionIcon::Minimize,"Minimize to session controls",buttonWidth)) ToggleMiniWindow();
        ImGui::SameLine(0,gap);
    }
    const bool restore=mini || IsZoomed(g_hMain);
    const bool changeSize=CaptionButton(restore ? CaptionIcon::Restore : CaptionIcon::Maximize,
        restore ? "Restore window" : "Maximize window",buttonWidth);
    if (changeSize) {
        if (mini) ToggleMiniWindow();
        else ShowWindow(g_hMain,restore ? SW_RESTORE : SW_MAXIMIZE);
    }
    ImGui::SameLine(0,gap);
    if (CaptionButton(CaptionIcon::Exit,"Detach Knightmare and leave the game running",buttonWidth)) g_uninjectRequest=true;
    titleDragArea={0,0,LONG(buttonX),LONG(start.y+35)};
    ImGui::Separator();
}
static std::string GroupDigits(uint64_t value) {
    std::string text = std::to_string(value);
    for (size_t i = text.size(); i > 3; i -= 3) text.insert(i - 3, 1, ',');
    return text;
}

static void DrawSessionMonitor() {
    static int selectedSkill = -1; // follow the Trainer skill until the user picks one
    const int mode=goalMode.load(), configured=goalSkill.load();
    const int skill = selectedSkill < 0 ? configured : selectedSkill;
    SessionProgress progress;
    int gainedLevels;
    uint64_t gold, kills;
    bool sampled;
    {
        std::lock_guard<std::mutex> lock(sessionSheetMutex);
        sampled = sessionSheet.player != 0;
        progress = sessionSheet.current;
        gainedLevels = progress.levels[8] - sessionSheet.start.levels[8];
        gold = sessionSheet.totals.gold;
        kills = sessionSheet.totals.killCount;
    }
    const bool live = sampled && characterOnline;
    const auto& runtime = SessionTimeText();
    const auto goldText = GroupDigits(gold), killText = GroupDigits(kills);
    char levelText[24];
    snprintf(levelText,sizeof(levelText),"%+d",gainedLevels);
    const char* labels[] = {"Runtime","Levels","Kills","Gold (gp)"};
    const char* values[] = {runtime.c_str(),sampled ? levelText : "-",sampled ? killText.c_str() : "-",sampled ? goldText.c_str() : "-"};
    auto* draw=ImGui::GetWindowDrawList();
    const auto p=ImGui::GetCursorScreenPos();
    const float width=ImGui::GetContentRegionAvail().x;
    const float split[]={0,.33f,.51f,.69f,1};
    Interface::Panel(draw,p,{p.x+width,p.y+44},Interface::stone,Interface::edge);
    for (int i=0;i<4;++i) {
        const float x=p.x+width*split[i],right=p.x+width*split[i+1];
        if (i) draw->AddLine({x,p.y+6},{x,p.y+38},Interface::edge);
        draw->AddText({x+7,p.y+3},Interface::muted,labels[i]);
        auto* font=Interface::heading ? Interface::heading : ImGui::GetFont();
        const float natural=font->CalcTextSizeA(19,FLT_MAX,0,values[i]).x;
        const float size=std::min(19.f,19.f*std::max(1.f,right-x-14)/std::max(1.f,natural));
        draw->AddText(font,size,{x+7,p.y+21},i==3 ? Interface::gold : Interface::ivory,values[i]);
    }
    ImGui::Dummy({width,44});

    auto progressRow = [&](bool choose, const std::string& label, const std::string& detail, int percent, ImU32 color) {
        const auto pos=ImGui::GetCursorScreenPos();
        const float h=ImGui::GetTextLineHeight()+5;
        if (choose) {
            if (ImGui::InvisibleButton("Choose monitored skill",{width,h},ImGuiButtonFlags_EnableNav)) ImGui::OpenPopup("Monitor skills");
        } else ImGui::Dummy({width,h});
        draw->AddText(pos,Interface::ivory,label.c_str());
        if (choose) {
            const float x=pos.x+ImGui::CalcTextSize(label.c_str()).x+8, y=pos.y+h*.39f;
            draw->AddTriangleFilled({x-3,y-2},{x+3,y-2},{x,y+2},Interface::gold);
        }
        draw->AddText({pos.x+width-ImGui::CalcTextSize(detail.c_str()).x,pos.y},Interface::muted,detail.c_str());
        draw->AddRectFilled({pos.x,pos.y+h-3},{pos.x+width,pos.y+h},Interface::stone);
        if (live && percent>0)
            draw->AddRectFilled({pos.x,pos.y+h-3},{pos.x+width*std::clamp(percent,0,100)/100.f,pos.y+h},color);
    };
    const int level = progress.levels[8], levelPercent=progress.percents[8], skillPercent=progress.percents[skill];
    const auto xpLeft = Knightmare::ExperienceToNextLevel(progress);
    const std::string levelLabel = live ? "To level " + std::to_string(int64_t(level)+1) : "Next level";
    const std::string levelDetail = !live ? "Waiting for character" : xpLeft ? GroupDigits(*xpLeft)+" XP left" : std::to_string(100-levelPercent)+"% left";
    progressRow(false, levelLabel, levelDetail, levelPercent, Interface::gold);
    if (live) ImGui::SetItemTooltip("Current level %d  /  %d%% complete\\n%s XP per hour",level,levelPercent,GroupDigits(g_xpPerHour.load()).c_str());
    const std::string skillLabel = live ? std::string(goalSkillNames[skill])+" to "+std::to_string(int64_t(progress.levels[skill])+1) : goalSkillNames[skill];
    progressRow(true,skillLabel,live ? std::to_string(100-skillPercent)+"% left" : "-",skillPercent,Interface::skill);
    if (live) ImGui::SetItemTooltip("%s %d  /  %d%% complete\nClick to choose a skill",goalSkillNames[skill],progress.levels[skill],skillPercent);
    else ImGui::SetItemTooltip("Choose a skill to watch");
    ImGui::SetNextWindowSizeConstraints({155,0},{width,145});
    if (ImGui::BeginPopup("Monitor skills")) {
        if (ImGui::Selectable("Follow trainer skill", selectedSkill < 0)) selectedSkill=-1;
        ImGui::Separator();
        for (int i=0;i<IM_ARRAYSIZE(goalSkillNames);++i) {
            if (ImGui::Selectable(goalSkillNames[i],selectedSkill==i)) selectedSkill=i;
        }
        ImGui::EndPopup();
    }

    if (mode!=NoGoal && !g_trainingMode) {
        ImGui::TextDisabled("Trainer off - goal logout is inactive");
    } else {
        if (HasSkillGoal(mode)) {
            const int target = goalLevel.load(), actual = progress.levels[configured];
            if (!live) ImGui::TextDisabled("%s goal %d  /  waiting",goalSkillNames[configured],target);
            else if (actual>=target) ImGui::Text("Goal reached  /  %s %d",goalSkillNames[configured],target);
            else ImGui::Text("Training goal  /  %s %d of %d",goalSkillNames[configured],actual,target);
        }
        if (HasTimeGoal(mode)) {
            const auto elapsed=onlineSeconds.load(), target=60ULL*goalMinutes.load();
            if (!live) ImGui::TextDisabled("Time goal  /  waiting");
            else ImGui::Text("Online %s  /  %s left",Knightmare::FormatSessionTime(elapsed).c_str(),
                             Knightmare::FormatSessionTime(target-std::min(elapsed,target)).c_str());
        }
    }
    const auto now=GetTickCount64(), healed=g_lastHeal.load(), looted=g_lastLoot.load();
    std::string activity;
    if (Paused()) activity="Paused - press Pause to resume";
    else if (!characterOnline) activity="Waiting for character";
    else if (logoutOwner) activity=TrainingLogoutStatus();
    else if (healed && now-healed<1500) activity="Healing";
    else if (looted && now-looted<1500) activity="Loot collected";
    else if (g_trainingMode) activity=std::string("Trainer / ")+TrainStateName(s_trainState);
    else if (g_attack && g_inCombat) activity="In combat";
    else if (g_cavebot) {
        std::lock_guard<std::mutex> lock(g_wpMtx);
        activity=g_waypoints.empty() ? "Waiting for a route" : "Walker / Waypoint "+std::to_string(g_currentWaypoint+1)+" of "+std::to_string(g_waypoints.size());
    } else if (g_attack) activity="Seeking target";
    else if (g_autoHeal) activity="Monitoring health";
    else if (g_looterEnabled) activity="Monitoring loot";
    else if (g_eat || g_mana || g_light || g_idle || maintainHaste) activity="Utilities active";
    else activity="Idle";
    const auto status=ImGui::GetCursorScreenPos();
    draw->AddCircleFilled({status.x+5,status.y+ImGui::GetTextLineHeight()*.5f},3.5f,
        Paused() ? Interface::gold : characterOnline ? Interface::skill : Interface::muted);
    ImGui::SetCursorPosX(ImGui::GetCursorPosX()+16);
    ImGui::TextUnformatted(activity.c_str());
}

static void ReadContainerSnapshotForUI() {
    std::lock_guard<std::mutex> lock(g_containerSnapshotMutex);
    memcpy(g_ContainerCache, g_publishedContainers, sizeof(g_ContainerCache));
    g_cacheValid = g_publishedContainersValid;
}

static void DrawOverviewVitals(float pageWidth, const SessionSheet& sheet) {
    if (ImGui::BeginTable("Vitals", ImGui::GetContentRegionAvail().x < 360.f ? 1 : 3, ImGuiTableFlags_SizingStretchSame)) {
        char value[48];
        const DWORD hp=MemDW(ADDR_HP), maxHP=MemDW(ADDR_MAX_HP);
        const DWORD mana=MemDW(ADDR_MANA), maxMana=MemDW(ADDR_MAX_MANA);
        snprintf(value,sizeof(value),"%u / %u",hp,maxHP);
        Interface::Metric("Health",value,maxHP ? float(hp)/maxHP : 0,Interface::health);
        snprintf(value,sizeof(value),"%u / %u",mana,maxMana);
        Interface::Metric("Mana",value,maxMana ? float(mana)/maxMana : 0,Interface::mana);
        int food = g_trackedFood.load();
        snprintf(value,sizeof(value),"%d:%02d / 20:00",food/60,food%60);
        Interface::Metric("Food estimate",value,float(food)/FOOD_MAX_TICKS,Interface::gold);
        ImGui::SetItemTooltip("Includes Auto-Eat and likely manual meals from open containers.\nDropping one food out of view can also count as a meal.");
        ImGui::EndTable();
    }
    const bool hasSample = sheet.player && characterOnline.load();
    Interface::Section("Character skills");
    const char* names[]={"Fist","Club","Sword","Axe","Distance","Shielding","Fishing","Magic"};
    if (ImGui::BeginTable("Skill progress",pageWidth>=725?4:2,ImGuiTableFlags_SizingStretchSame)) {
        for (int i=0;i<IM_ARRAYSIZE(names);++i) {
            const int level=hasSample ? sheet.current.levels[i] : MemInt(i==7 ? ADDR_MAGIC_LVL : Tibia772::SkillLevels+i*4);
            const int pct=hasSample ? sheet.current.percents[i] : std::clamp(MemInt(i==7 ? Tibia772::MagicLevelPercent : Tibia772::SkillPercents+i*4),0,100);
            char value[48];
            snprintf(value,sizeof(value),"Lv %d   %d%%",level,pct);
            Interface::Metric(names[i],value,pct/100.f,Interface::skill);
        }
        ImGui::EndTable();
    }
}

static void DrawCombatPage() {
    bool atk = g_attack;
    if (Interface::Switch("Targetting", &atk)) SetModuleEnabled(Interface::Combat,atk);
    ImGui::TextWrapped("Targetting can select a creature from several tiles away if a tile beside it is reachable.");
    Interface::Section("Target priority");
    ImGui::TextWrapped("Drag monsters into priority order. The top row is priority 1. Use * for other known monsters.");
    {
        std::lock_guard<std::mutex> lk(g_targetMtx);
        int from=-1,to=-1;
        int preview=-1;
        for (int i = 0; i < (int)g_targetList.size(); i++) {
            ImGui::PushID(i);
            auto& target=g_targetList[i];
            ImGui::BeginGroup();
            const float available=ImGui::GetContentRegionAvail().x;
            const float height=ImGui::GetFrameHeight();
            const auto p=ImGui::GetCursorScreenPos();
            ImGui::InvisibleButton("Reorder target",{24,height});
            const bool held=ImGui::IsItemActive(),hover=ImGui::IsItemHovered();
            auto* draw=ImGui::GetWindowDrawList();
            Interface::Panel(draw,p,{p.x+24,p.y+height},held ? Interface::raised : Interface::stone);
            for (int y=-1;y<=1;++y) for (int x=0;x<2;++x)
                draw->AddCircleFilled({p.x+10+x*4.f,p.y+height*.5f+y*4.f},1.2f,hover || held ? Interface::gold : Interface::muted);
            if (hover || held) ImGui::SetMouseCursor(ImGuiMouseCursor_ResizeAll);
            if (ImGui::BeginDragDropSource()) {
                ImGui::SetDragDropPayload("CombatTarget",&i,sizeof(i));
                ImGui::TextUnformatted(target.name);
                ImGui::TextDisabled("Priority %d",target.priority);
                ImGui::EndDragDropSource();
            } else if (hover) ImGui::SetItemTooltip("Drag to reorder");
            ImGui::SameLine();
            const bool inlinePriority=available>=350;
            ImGui::SetNextItemWidth(std::max(80.f,std::min(280.f,available-(inlinePriority ? 235.f : 34.f))));
            ImGui::InputTextWithHint("##name","Monster name",target.name,sizeof(target.name));
            if (inlinePriority) ImGui::SameLine();
            ImGui::AlignTextToFramePadding();
            ImGui::TextColored(ImGui::ColorConvertU32ToFloat4(Interface::gold),"Priority %d",target.priority);
            ImGui::SameLine();
            const bool remove=ImGui::Button("Remove");
            ImGui::EndGroup();
            ListInsertionTarget("CombatTarget",i,from,to,&preview);
            if (remove) {
                g_targetList.erase(g_targetList.begin() + i);
                AssignTargetRanks(g_targetList);
                ImGui::PopID(); break;
            }
            ImGui::PopID();
        }
        if (MovePriorityRow(g_targetList,from,to)) {
            AssignTargetRanks(g_targetList);
            Log(Area::Combat, "%s moved from priority %d to %d.",g_targetList[to].name,from+1,to+1);
        } else if (preview>=0) {
            ImGui::TextColored(ImGui::ColorConvertU32ToFloat4(Interface::gold),"Drop at priority %d",preview+1);
        }
        if (ImGui::Button("+ Add Monster")) {
            TargetEntry t; memset(&t, 0, sizeof(t));
            t.priority = (int)g_targetList.size() + 1;
            strncpy_s(t.name, "Monster Name", 63);
            g_targetList.push_back(t);
        }
        ImGui::SameLine();
        if (ImGui::Button("+ Add all monsters")) {
            bool alreadyHas = false;
            for (auto& t : g_targetList)
                if (strcmp(t.name, "*") == 0) { alreadyHas = true; break; }
            if (!alreadyHas) {
                TargetEntry t; memset(&t, 0, sizeof(t));
                t.priority = static_cast<int>(g_targetList.size())+1;
                strncpy_s(t.name, "*", 63);
                g_targetList.push_back(t);
            }
        }
    }
}

static void DrawLooterPage() {
    ReadContainerSnapshotForUI();
    bool loot = g_looterEnabled;
    if (Interface::Switch("Enable Looter", &loot)) SetModuleEnabled(Interface::Looter,loot);

    {
        Interface::Section("Backpacks");
        // BP type selection â€” bot opens these automatically when looter is enabled.
        // Main BP = your equipped backpack (inventory slot 3).
        // Gold BP = a bag/backpack of this type found inside the main BP.
        ImGui::Separator();
        {
            auto selectContainer = [](const char* label, std::atomic<DWORD>& configured,
                                      std::atomic<int>& ci, ContainerChain& pending, std::atomic<DWORD>& child) {
                const DWORD selected = configured.load();
                ImGui::SetNextItemWidth(200);
                if (!ImGui::BeginCombo(label, BackpackLabel(selected).c_str())) return;
                for (const auto& pack : BACKPACKS) {
                    const std::string option = std::string(pack.name) + " (" + std::to_string(pack.id) + ")";
                    if (ImGui::Selectable(option.c_str(), pack.id == selected)) {
                        std::lock_guard<std::mutex> tickLock(profileTickMutex);
                        configured = pack.id;
                        ci = -1;
                        child = 0;
                        pending = {};
                    }
                    if (pack.id == selected) ImGui::SetItemDefaultFocus();
                }
                ImGui::EndCombo();
            };
            selectContainer("Main Container", g_mainBpItemId, g_mainContainerCI, mainChain, mainChainType);
            selectContainer("Gold Container", g_goldBpItemId, g_goldContainerCI, goldChain, goldChainType);
        }
        const int main = g_mainContainerCI, gold = g_goldContainerCI;
        const DWORD mainType = MainType(), goldType = GoldType();
        ImGui::TextDisabled("Main: %s (%s)", BackpackLabel(mainType).c_str(), MatchesBackpack(main,mainType) ? "open" : "waiting");
        ImGui::SameLine();
        ImGui::TextDisabled("Gold: %s (%s)", BackpackLabel(goldType).c_str(), gold != main && MatchesBackpack(gold,goldType) ? "open" : "waiting");


        // Cap limit
        ImGui::Separator();
        bool capL = g_capLimitEnabled;
        if (Interface::Switch("Capacity limit", &capL)) SetLoggedFlag(g_capLimitEnabled,capL,"Capacity limit");
        if (capL) {
            int minC = g_minCapThreshold;
            if (ImGui::SliderInt("Min cap##capslider", &minC, 10, 500)) g_minCapThreshold = minC;
        }

        // Loot filter
        ImGui::Separator();
        Interface::Section("Loot list");
        ImGui::TextDisabled("Only items on this list are collected.");
        {
            std::lock_guard<std::mutex> lk(g_lootMtx);
            for (int i = 0; i < (int)g_customLootList.size(); i++) {
                ImGui::PushID(i);
                ImGui::Text("[%u] %s", g_customLootList[i].id, g_customLootList[i].name);
                ImGui::SameLine();
                if (ImGui::SmallButton("X")) {
                    g_customLootList.erase(g_customLootList.begin() + i);
                    ImGui::PopID(); break;
                }
                ImGui::PopID();
            }
            static char newLootName[64] = "";
            static char newLootError[80] = "";
            ImGui::SetNextItemWidth(220); ImGui::InputTextWithHint("##lootname", "Item name", newLootName, 64);
            ImGui::SameLine();
            if (ImGui::SmallButton("Add##lootadd") && newLootName[0]) {
                std::string lower = newLootName;
                for (char& c : lower) c = (char)tolower((unsigned char)c);
                auto it = g_itemNameTable.find(lower);
                if (it != g_itemNameTable.end()) {
                    LootItem li; li.id = it->second; strncpy_s(li.name, newLootName, 63);
                    g_customLootList.push_back(li);
                    newLootName[0] = '\0'; newLootError[0] = '\0';
                }
                else {
                    snprintf(newLootError, sizeof(newLootError), "Unknown: '%s'", newLootName);
                }
            }
            if (newLootError[0]) ImGui::TextColored(ImVec4(1.f, 0.4f, 0.4f, 1.f), "%s", newLootError);
        }


    }
}

static void DrawHealerPage() {
    bool heal = g_autoHeal;
    if (Interface::Switch("Enable healing", &heal)) SetModuleEnabled(Interface::Healer,heal);
    bool cure=curePoison;
    if (Interface::Switch("Cure poison",&cure)) SetLoggedFlag(curePoison,cure,"Cure poison");
    Interface::Section("Healing priority");
    ImGui::TextWrapped("First usable rule wins. Put emergency heals first. Runes are used on yourself from open containers.");
    {
        ImGui::Separator();
        std::lock_guard<std::mutex> lk(g_healMtx);
        int from=-1,to=-1;
        for (int i = 0; i < (int)g_healRules.size(); i++) {
            ImGui::PushID(i);
            HealRule& r = g_healRules[i];
            ImGui::PushStyleVar(ImGuiStyleVar_ChildRounding,3);
            ImGui::BeginChild("Rule",{0,0},ImGuiChildFlags_Borders|ImGuiChildFlags_AutoResizeY);
            const float avail=ImGui::GetContentRegionAvail().x;
            const auto& style=ImGui::GetStyle();
            const float actions=ImGui::CalcTextSize("Up").x+ImGui::CalcTextSize("Down").x+
                ImGui::CalcTextSize("Remove").x+6*style.FramePadding.x+3*style.ItemSpacing.x;
            const bool inlineActions=avail-actions>=125;
            HealingRuleHeader(i,r,std::max(1.f,inlineActions ? avail-actions : avail));
            if (inlineActions) ImGui::SameLine();
            ImGui::BeginDisabled(i==0);
            const bool up=ImGui::Button("Up");
            ImGui::EndDisabled();
            ImGui::SameLine();
            ImGui::BeginDisabled(i+1==static_cast<int>(g_healRules.size()));
            const bool down=ImGui::Button("Down");
            ImGui::EndDisabled();
            ImGui::SameLine();
            const bool remove=ImGui::Button("Remove");
            int action=static_cast<int>(r.action);
            ImGui::SetNextItemWidth(190);
            if (ImGui::Combo("Action",&action,healActions,IM_ARRAYSIZE(healActions)))
                r.action=static_cast<HealAction>(action);
            if (r.action==HealAction::Spell) {
                ImGui::SetNextItemWidth(155);
                ImGui::InputTextWithHint("##spell","Spell words",r.spell,sizeof(r.spell));
                ImGui::SameLine();
                ImGui::SetNextItemWidth(65);
                ImGui::InputInt("Mana cost",&r.manaCost,0);
            }
            const char* ops[]={"At or below","At or above"};
            const char* metrics[]={"Percent","Points"};
            int op=r.op, metric=r.metric;
            const float labelWidth=std::max(ImGui::CalcTextSize(ops[0]).x,ImGui::CalcTextSize(ops[1]).x);
            ImGui::SetNextItemWidth(labelWidth + 2*ImGui::GetStyle().FramePadding.x + ImGui::GetFrameHeight() + 1);
            if (ImGui::Combo("##condition",&op,ops,2)) r.op=(HealOperator)op;
            ImGui::SameLine();
            ImGui::SetNextItemWidth(60);
            ImGui::InputInt("##threshold",&r.value,0);
            ImGui::SameLine();
            ImGui::SetNextItemWidth(98);
            if (ImGui::Combo("of health",&metric,metrics,2)) r.metric=(HealMetric)metric;
            ImGui::EndChild();
            ListInsertionTarget("HealingRule",i,from,to);
            ImGui::PopStyleVar();
            if (up || down) { std::swap(r,g_healRules[i+(up ? -1 : 1)]); ImGui::PopID(); break; }
            if (remove) { g_healRules.erase(g_healRules.begin()+i); ImGui::PopID(); break; }
            ImGui::PopID();
        }
        if (MovePriorityRow(g_healRules,from,to))
            Log(Area::Healer, "Moved healing rule from priority %d to %d.",from+1,to+1);
        if (ImGui::Button("+ Add Rule")) {
            HealRule r; memset(&r, 0, sizeof(r));
            strncpy_s(r.spell, "exura", 63); r.value = 60; r.op = OP_BELOW; r.metric = MET_PERCENT; r.manaCost = 25;
            g_healRules.push_back(r);
        }
    }
}

enum class WebhookAction { None, Edit, Remove };

struct NotificationEditor {
    unsigned mask;
    int limit;
    WebhookAction action = WebhookAction::None;
    char url[512]{};
    std::string error;
    const char* confirmation = "";
    double confirmationUntil = 0;

    void Confirm(const char* message) {
        confirmation = message;
        confirmationUntil = ImGui::GetTime() + 5.0;
    }

    explicit NotificationEditor(Knightmare::NotificationRules rules) : mask(rules.mask), limit(rules.capacityLimit) {}

    void Open(WebhookAction next) {
        SecureZeroMemory(url, sizeof(url));
        error.clear();
        confirmationUntil = 0;
        action = next;
    }
};

static std::string_view TrimWebhook(std::string_view text) {
    const auto start = text.find_first_not_of(" \t\r\n");
    return start == text.npos ? std::string_view{} : text.substr(start, text.find_last_not_of(" \t\r\n") - start + 1);
}

static bool SaveNotificationSettings(Knightmare::DiscordSettings settings, NotificationEditor& editor) {
    if (!Knightmare::StoreDiscordSettings(settings)) {
        editor.error = "Windows couldn't save this change. Try again.";
        return false;
    }
    discordAlarms.Configure(std::move(settings));
    editor.Open(WebhookAction::None);
    return true;
}

static void DrawWebhookCard(NotificationEditor& editor, bool report) {
    const char* title = report ? "Character report destination" : "Alarm destination";
    const auto suffix = discordAlarms.WebhookIdSuffix(report);
    const bool shared = report && !discordAlarms.WebhookIdSuffix().empty();
    const bool saved = !suffix.empty();
    ImGui::PushStyleColor(ImGuiCol_ChildBg, Interface::stone);
    ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding, {14,12});
    if (ImGui::BeginChild(title, {0,0},
        ImGuiChildFlags_Borders | ImGuiChildFlags_AutoResizeY | ImGuiChildFlags_AlwaysUseWindowPadding)) {
        const auto start = ImGui::GetCursorScreenPos();
        auto* draw = ImGui::GetWindowDrawList();
        const float barHeight = ImGui::GetTextLineHeightWithSpacing()*2;
        draw->AddRectFilled(start, {start.x+3, start.y+barHeight}, saved ? Interface::skill : Interface::brass, 1);
        const float cardWidth = ImGui::GetContentRegionAvail().x;
        ImGui::Indent(12);
        ImGui::BeginGroup();
        ImGui::PushFont(Interface::heading, 23);
        ImGui::TextUnformatted(title);
        ImGui::PopFont();
        if (saved) {
            ImGui::TextColored(ImGui::ColorConvertU32ToFloat4(Interface::skill), "1 webhook saved");
            ImGui::SameLine(0,12);
            ImGui::TextDisabled("ID ending in %s", suffix.c_str());
        } else ImGui::TextDisabled(shared ? "Using the alarm destination" : "0 webhooks saved");
        ImGui::EndGroup();
        ImGui::Unindent(12);

        if (editor.action == WebhookAction::None) {
            const float padding = 2*ImGui::GetStyle().FramePadding.x;
            const float actionsWidth = saved ? ImGui::CalcTextSize("Replace webhook").x + ImGui::CalcTextSize("Remove...").x +
                2*padding + ImGui::GetStyle().ItemSpacing.x : ImGui::CalcTextSize("Add webhook").x + padding;
            if (cardWidth > 530.f) ImGui::SameLine(ImGui::GetStyle().WindowPadding.x + cardWidth - actionsWidth);
            if (ImGui::Button(saved ? "Replace webhook" : "Add webhook")) editor.Open(WebhookAction::Edit);
            if (saved) {
                ImGui::SameLine();
                if (ImGui::Button("Remove...")) editor.Open(WebhookAction::Remove);
            } else ImGui::TextWrapped(report ? "Add a webhook to send the character report to its own channel." : "Send selected events to this channel.");
        } else if (editor.action == WebhookAction::Edit) {
            ImGui::TextWrapped(saved ? "Paste the new Discord webhook URL to replace the saved destination." :
                                       "Paste the webhook URL copied from your Discord channel.");
            const float pasteWidth = ImGui::CalcTextSize("Paste").x + 2*ImGui::GetStyle().FramePadding.x;
            ImGui::SetNextItemWidth(std::max(80.f, ImGui::GetContentRegionAvail().x - pasteWidth - ImGui::GetStyle().ItemSpacing.x));
            if (ImGui::InputTextWithHint("##Webhook URL", "Webhook URL", editor.url, sizeof(editor.url), ImGuiInputTextFlags_Password))
                editor.error.clear();
            ImGui::SameLine();
            if (ImGui::Button("Paste")) {
                const char* clipboard = ImGui::GetClipboardText();
                const auto text = TrimWebhook(clipboard ? clipboard : "");
                if (Knightmare::ValidDiscordWebhook(text)) {
                    memcpy(editor.url, text.data(), text.size());
                    editor.url[text.size()] = 0;
                    editor.error.clear();
                } else editor.error = "Copy a Discord webhook URL, then paste it here.";
            }
            ImGui::BeginDisabled(!editor.url[0]);
            if (ImGui::Button(saved ? "Save replacement" : "Save webhook")) {
                const auto candidate = TrimWebhook(editor.url);
                if (!Knightmare::ValidDiscordWebhook(candidate))
                    editor.error = "Use the full URL starting with https://discord.com/api/webhooks/.";
                else {
                    auto updated = discordAlarms.Settings();
                    if (report) updated.reportUrl = candidate;
                    else updated.url = candidate;
                    if (!report && !saved) { updated.mask = editor.mask; updated.capacityLimit = editor.limit; }
                    if (SaveNotificationSettings(std::move(updated), editor))
                        editor.Confirm(saved ? "Destination replaced." : "Destination saved.");
                }
            }
            ImGui::EndDisabled();
            ImGui::SameLine();
            if (ImGui::Button("Cancel")) editor.Open(WebhookAction::None);
        } else {
            ImGui::TextWrapped(report ? (shared ? "Remove this webhook and use the alarm channel for reports?" :
                "Remove this webhook and turn off character reports?") : "Remove the alarm webhook and clear its event choices?");
            if (ImGui::Button("Remove webhook")) {
                auto updated = discordAlarms.Settings();
                if (report) updated.reportUrl.clear();
                else {
                    updated.url.clear();
                    updated.mask = 0;
                    updated.capacityLimit = 50;
                }
                if (updated.ReportUrl().empty()) updated.characterReport = false;
                if (SaveNotificationSettings(std::move(updated), editor)) {
                    editor = NotificationEditor(discordAlarms.Rules());
                    editor.Confirm("Destination removed.");
                }
            }
            ImGui::SameLine();
            if (ImGui::Button("Keep webhook")) editor.Open(WebhookAction::None);
        }
        if (!editor.error.empty()) {
            ImGui::PushStyleColor(ImGuiCol_Text, Interface::health);
            ImGui::TextWrapped("%s",editor.error.c_str());
            ImGui::PopStyleColor();
        } else if (ImGui::GetTime() < editor.confirmationUntil)
            ImGui::TextColored(ImGui::ColorConvertU32ToFloat4(Interface::skill), "%s", editor.confirmation);
        const auto status = discordAlarms.Status();
        if (!report && saved && !status.empty() && status != "Webhook saved." && status != "No webhook configured.")
            ImGui::TextWrapped("%s", status.c_str());
    }
    ImGui::EndChild();
    ImGui::PopStyleVar();
    ImGui::PopStyleColor();
}

struct NotificationOption { DiscordAlarm kind; const char* label; const char* repeatRule; };
static void DrawNotificationGroup(const char* title, const NotificationOption* options, int count,
                                  NotificationEditor& editor) {
    Interface::Section(title);
    for (int i=0; i<count; ++i) {
        const auto& option = options[i];
        const unsigned bit = 1u << unsigned(option.kind);
        bool enabled = (editor.mask & bit) != 0;
        if (Interface::Switch(option.label, &enabled)) editor.mask = enabled ? editor.mask | bit : editor.mask & ~bit;
        if (ImGui::IsItemHovered()) ImGui::SetTooltip("%s", option.repeatRule);
        if (option.kind == DiscordAlarm::LowCapacity && enabled) {
            ImGui::SetNextItemWidth(125);
            if (ImGui::InputInt("Alert below", &editor.limit)) editor.limit = std::clamp(editor.limit, 1, 1000000);
        }
    }
}

static void DrawCharacterReportOptions(NotificationEditor& editor, bool saved) {
    Interface::Section("Character report");
    saved = saved || !discordAlarms.WebhookIdSuffix(true).empty();
    bool enabled = discordAlarms.Rules().characterReport;
    ImGui::BeginDisabled(!saved);
    if (Interface::Switch("Update a character report in Discord", &enabled)) {
        auto updated = discordAlarms.Settings();
        updated.characterReport = enabled;
        if (SaveNotificationSettings(std::move(updated), editor))
            editor.Confirm(enabled ? "Character report enabled." : "Character report disabled.");
    }
    ImGui::EndDisabled();
    ImGui::TextWrapped(saved ? "One message for the logged-in character, refreshed every 30 minutes." :
        "Save a Discord webhook above to enable the report.");
    if (!enabled || !saved) return;
    const auto status = discordAlarms.ReportStatus();
    if (!status.empty()) ImGui::TextWrapped("%s", status.c_str());
    if (discordAlarms.ReportNeedsLink()) {
        static char messageId[24]{};
        ImGui::TextWrapped("Discord did not confirm the first post. If it appeared, copy its message ID to resume editing it. "
            "If the channel has no report, create one.");
        ImGui::SetNextItemWidth(200);
        ImGui::InputTextWithHint("##ReportId", "Discord message ID", messageId, sizeof(messageId), ImGuiInputTextFlags_CharsDecimal);
        ImGui::SameLine();
        ImGui::BeginDisabled(!messageId[0]);
        bool link = ImGui::Button("Link message");
        ImGui::EndDisabled();
        if (link || ImGui::Button("Create missing report")) {
            if (Knightmare::RecoverDiscordReport(discordAlarms.Settings().ReportUrl(), link ? messageId : "")) {
                discordAlarms.RetryReport();
                messageId[0] = 0;
                editor.error.clear();
            } else editor.error = "Could not update the report reference. Check the message ID and try again.";
        }
    }
}

static void DrawNotificationsPage() {
    static NotificationEditor editor(discordAlarms.Rules());
    static constexpr NotificationOption alarms[] = {
        {DiscordAlarm::Player, "Player Alert", "A new player can alert immediately. Repeat sightings have a 5-minute cooldown per player."},
        {DiscordAlarm::Skull, "Skulled player", "A skull sighting has its own 5-minute cooldown per player."},
        {DiscordAlarm::PrivateMessage, "Private message", "One alert per sender every 30 minutes. Only the sender's name is shared."},
        {DiscordAlarm::Health, "Low Health", "Another drop after recovery can alert after 2 minutes."},
        {DiscordAlarm::Disconnect, "Disconnected", "Once per disconnect, with a 1-minute cooldown after reconnecting."},
        {DiscordAlarm::Path, "Walker stuck", "Once per blockage. The same waypoint can alert again after 5 minutes."}
    };
    static constexpr NotificationOption character[] = {
        {DiscordAlarm::LevelGain, "Character level gained", "Once per observed level increase."},
        {DiscordAlarm::SkillGain, "Skill level gained", "Once per skill increase, including magic level."},
        {DiscordAlarm::Death, "Character died", "Once per death. Rearms after the character is alive again."},
        {DiscordAlarm::FullBags, "Loot container full", "Main and gold containers alert separately, with a 5-minute cooldown each."},
        {DiscordAlarm::LowCapacity, "Low carrying capacity", "Another drop after recovery can alert after 2 minutes."}
    };

    static NotificationEditor reportEditor(discordAlarms.Rules());
    Interface::Section("Discord destinations");
    DrawWebhookCard(editor, false);
    DrawWebhookCard(reportEditor, true);
    const auto stored = discordAlarms.Rules();
    const bool saved = !discordAlarms.WebhookIdSuffix().empty();
    DrawCharacterReportOptions(reportEditor, saved);
    const bool dirty = editor.mask != stored.mask || editor.limit != stored.capacityLimit;
    unsigned selected = 0;
    for (unsigned bits = editor.mask; bits; bits &= bits-1) ++selected;
    ImGui::Spacing();
    ImGui::Text("%u of %u events selected", selected, unsigned(DiscordAlarm::Count));
    if (saved && dirty) {
        ImGui::SameLine();
        if (ImGui::Button("Save event choices")) {
            auto updated = discordAlarms.Settings();
            updated.mask = editor.mask;
            updated.capacityLimit = editor.limit;
            if (Knightmare::StoreDiscordSettings(updated)) {
                discordAlarms.Configure(std::move(updated));
                editor.error.clear();
                editor.Confirm("Event choices saved.");
            } else editor.error = "Windows couldn't save your event choices. Try again.";
        }
        ImGui::SetItemTooltip("Apply your changes to the saved webhook.");
    }
    if (dirty) ImGui::TextDisabled(saved ? "Unsaved event choices" : "Save a webhook to apply these choices.");
    const bool wide = ImGui::GetContentRegionAvail().x >= 620.f;
    if (ImGui::BeginTable("Notification groups", wide ? 2 : 1, ImGuiTableFlags_SizingStretchSame)) {
        ImGui::TableNextColumn();
        DrawNotificationGroup("Alarms", alarms, IM_ARRAYSIZE(alarms), editor);
        ImGui::TableNextColumn();
        DrawNotificationGroup("Character and inventory", character, IM_ARRAYSIZE(character), editor);
        ImGui::EndTable();
    }
}

static void DrawAlarmsPage() {
    const char* labels[]={"Player Alert","Private message","Low health","Skulled player"};
    for (int i=0;i<AlarmCount;++i) {
        bool enabled=alarmEnabled[i];
        if (Interface::Switch(labels[i],&enabled)) SetLoggedFlag(alarmEnabled[i],enabled,labels[i]);
        if (i==HealthAlarm) {
            int pct=alarmHealthPercent;
            if (ImGui::SliderInt("HP below",&pct,1,100,"%d%%")) alarmHealthPercent=pct;
        }
    }
    ImGui::Separator();
    bool pathAlarm = walkerPathAlarm;
    bool disconnected=disconnectAlarm;
    if (Interface::Switch("Disconnected",&disconnected)) SetLoggedFlag(disconnectAlarm,disconnected,"Disconnect alarm");
    if (Interface::Switch("Walker stuck",&pathAlarm)) SetLoggedFlag(walkerPathAlarm,pathAlarm,"Walker path alarm");
    std::string last;
    { std::lock_guard<std::mutex> lock(alarmMutex); last=latestAlarm; }
    if (!last.empty()) ImGui::TextWrapped("Last alarm: %s",last.c_str());

}

static void DrawUtilitiesPage() {
    Interface::Section("Food");
    // Auto-Eat
    bool eat = g_eat;
    if (Interface::Switch("Auto-Eat", &eat)) SetLoggedFlag(g_eat,eat,"Auto-Eat");
    if (ImGui::IsItemHovered()) ImGui::SetTooltip("Eats from open corpses and inventory containers.");
    const char* eatModes[]={"Always eat","Below threshold"};
    int eatMode=limitEatingByFood ? 1 : 0;
    ImGui::SetNextItemWidth(155);
    if (ImGui::Combo("##eatMode",&eatMode,eatModes,IM_ARRAYSIZE(eatModes)))
        SetLoggedFlag(limitEatingByFood,eatMode==1,"Food threshold");
    if (eatMode==1) {
        ImGui::SameLine();
        int pct=g_eatThresholdPct;
        ImGui::SetNextItemWidth(110);
        if (ImGui::SliderInt("##eatpct",&pct,0,100,"%d%%")) g_eatThresholdPct=pct;
        const int seconds=pct*FOOD_MAX_TICKS/100;
        ImGui::SameLine();
        ImGui::TextDisabled("(%d:%02d remaining)",seconds/60,seconds%60);
    }
    ImGui::SameLine();
    const int fed=g_hungerSessionFed;
    ImGui::TextDisabled("Food added this session  %d:%02d",fed/60,fed%60);

    Interface::Section("Spell casting");
    // Mana trainer
    bool mtr = g_mana;
    if (Interface::Switch("Mana Trainer", &mtr)) SetLoggedFlag(g_mana,mtr,"Mana Trainer");
    {
        std::lock_guard<std::mutex> lk(g_settingsMtx);
        int mc=g_manaCost, mp=g_manaPct;
        ImGui::AlignTextToFramePadding();
        ImGui::TextUnformatted("Spell");
        ImGui::SameLine();
        ImGui::SetNextItemWidth(150);
        ImGui::InputText("##ms",g_manaSpell,sizeof(g_manaSpell));
        ImGui::SameLine(0,16);
        ImGui::TextUnformatted("Mana cost");
        ImGui::SameLine();
        ImGui::SetNextItemWidth(64);
        if (ImGui::InputInt("##mc",&mc,0)) g_manaCost=mc;
        ImGui::SameLine(0,16);
        ImGui::TextUnformatted("Cast at");
        ImGui::SameLine();
        ImGui::SetNextItemWidth(100);
        if (ImGui::SliderInt("##mp",&mp,10,100,"%d%%")) g_manaPct=mp;
        ImGui::SameLine();
        ImGui::TextUnformatted("mana");
    }
    ImGui::Separator();

    Interface::Section("Haste");
    bool haste=maintainHaste;
    if (Interface::Switch("Maintain haste",&haste)) SetLoggedFlag(maintainHaste,haste,"Maintain haste");
    int choice=hasteChoice;
    const char* spellNames[]={hasteSpells[0].words,hasteSpells[1].words};
    if (ImGui::Combo("Haste spell",&choice,spellNames,IM_ARRAYSIZE(spellNames))) hasteChoice=choice;
    const int conditions=observedConditions.load();
    if (haste) ImGui::TextUnformatted(conditions<0 ? "Haste status unavailable" : (conditions & hasteIcon) ? "Haste active" : "Haste inactive");
    ImGui::Separator();
    Interface::Section("Client controls");
    bool lt = g_light;
    if (Interface::Switch("Light Hack", &lt)) SetLoggedFlag(g_light,lt,"Light Hack");

    bool idl = g_idle;
    if (Interface::Switch("Anti-Idle", &idl)) SetLoggedFlag(g_idle,idl,"Anti-Idle");

    ImGui::Separator();
}

static void DrawWalkerPage() {
    bool cb = g_cavebot;
    DrawRouteOverview(MemInt(ADDR_PLAYER_Z));
    if (Interface::Switch("Enable walker", &cb)) SetModuleEnabled(Interface::Walker,cb);
    if (ImGui::BeginTabBar("Route workspace")) {
    if (ImGui::BeginTabItem("Waypoints")) {
        DrawWaypointList();
        ImGui::EndTabItem();
    }
    if (ImGui::BeginTabItem("Record waypoint")) {
    int px = MemInt(ADDR_PLAYER_X), py = MemInt(ADDR_PLAYER_Y), pz = MemInt(ADDR_PLAYER_Z);

    // Leave room for the adjacent tile used by directional actions.
    const bool validPosition = px > 0 && px < 65535 && py > 0 && py < 65535 && pz >= 0 && pz <= 15;
    if (validPosition) ImGui::TextDisabled("Record current tile: %d, %d, %d", px, py, pz);
    else ImGui::TextDisabled("Player position unavailable.");
    ImGui::BeginDisabled(!validPosition);
    if (ImGui::Button("Node")) AddWaypoint(px,py,pz,WPT_NODE);
    ImGui::SameLine();
    if (ImGui::Button("Stand")) AddWaypoint(px,py,pz,WPT_STAND);
    static Waypoint pending{};
    auto directionButton=[&](WPType type) {
        if (ImGui::Button(type == WPT_STAND ? "Stand Direction" : GetWpTypeName(type))) {
            pending = {px, py, pz, type, 0, 0, 0};
            ImGui::OpenPopup("Choose waypoint direction");
        }
    };
    ImGui::SameLine(); directionButton(WPT_STAND);
    static int s_waitMs=1000;
    ImGui::SetNextItemWidth(180);
    ImGui::InputInt("Wait (ms)",&s_waitMs,0);
    s_waitMs=std::max(0,s_waitMs);
    ImGui::SameLine();
    if (ImGui::Button("Add wait")) AddWaypoint(px,py,pz,WPT_WAIT,s_waitMs);
    for (WPType type : {WPT_USE,WPT_TURN,WPT_LADDER,WPT_ROPE,WPT_SHOVEL,WPT_MACHETE}) {
        if (type!=WPT_USE && type!=WPT_ROPE) ImGui::SameLine();
        directionButton(type);
    }            ImGui::EndDisabled();
    if (ImGui::BeginPopup("Choose waypoint direction")) {
        ImGui::Text("%s at (%d, %d, %d)", GetWpTypeName(pending.type), pending.x, pending.y, pending.z);
        const float width = ImGui::CalcTextSize("Centre").x + 2 * ImGui::GetStyle().FramePadding.x;
        const float left = ImGui::GetCursorPosX();
        const float middle = left + width + ImGui::GetStyle().ItemSpacing.x;
        auto choose = [&](const char* label, int dx, int dy) {
            if (!ImGui::Button(label, ImVec2(width, 0))) return;
            const int x = pending.x + dx, y = pending.y + dy;
            if (pending.type == WPT_STAND) AddWaypoint(x, y, pending.z, WPT_STAND);
            else AddWaypoint(pending.x, pending.y, pending.z, pending.type, 0, x, y);
            ImGui::CloseCurrentPopup();
        };
        ImGui::SetCursorPosX(middle);
        choose("North", 0, -1);
        choose("West", -1, 0);
        ImGui::SameLine();
        if (pending.type == WPT_USE || pending.type == WPT_LADDER || pending.type == WPT_STAND)
            choose("Centre", 0, 0);
        else
            ImGui::Dummy(ImVec2(width, ImGui::GetFrameHeight()));
        ImGui::SameLine();
        choose("East", 1, 0);
        ImGui::SetCursorPosX(middle);
        choose("South", 0, 1);
        ImGui::EndPopup();
    }
    if (ImGui::TreeNode("Labels and scripts")) {
    static char labelText[96]{}, scriptText[512]{};
    ImGui::InputText("Label name", labelText, sizeof(labelText));
    ImGui::SameLine();
    if (ImGui::Button("Add Label") && labelText[0]) {
        std::lock_guard<std::mutex> lock(g_wpMtx);
        if (std::none_of(g_waypoints.begin(), g_waypoints.end(), [&](const Waypoint& wp) {
                return wp.type == WPT_LABEL && wp.text == labelText;
            })) {
            g_waypoints.push_back({0,0,0,WPT_LABEL,0,0,0,labelText});
            labelText[0] = 0;
        } else Log(Area::Walker, Severity::Warning, "Label already exists: %s", labelText);
    }
    ImGui::InputText("Lua one-liner", scriptText, sizeof(scriptText));
    ImGui::SameLine();
    if (ImGui::Button("Add Script") && scriptText[0]) {
        AddWaypoint(0,0,0,WPT_SCRIPT,0,0,0,scriptText);
        scriptText[0] = 0;
    }
    ImGui::TextDisabled("Walker.Goto, Walker.ConditionalGoto, Self.Health, Self.Mana, Self.Cap");
    ImGui::TreePop();
    }

        ImGui::EndTabItem();
    }
    ImGui::EndTabBar();
    }
}

static void DrawTrainerPage() {
    int px = MemInt(ADDR_PLAYER_X), py = MemInt(ADDR_PLAYER_Y), pz = MemInt(ADDR_PLAYER_Z);

    // Enable/disable
    bool tm = g_trainingMode;
    ImGui::TextWrapped("Set two distinct tiles on the same floor. Training enables combat and healing. The trainer can attack any reachable monster. With no healing rules, it casts exura at 60%% health.");
    auto spots = ReadTrainingSpots();
    const char* setup=TrainerSetupNeeded(spots);
    ImGui::BeginDisabled(!tm && setup);
    if (Interface::Switch("Training Mode",&tm)) SetModuleEnabled(Interface::Training,tm);
    ImGui::EndDisabled();
    if (!tm && setup) ImGui::TextWrapped("Trainer setup: %s.",setup);
    Interface::Section("Training goal");
    ImGui::BeginDisabled(tm || logoutOwner!=0);
    const char* goalOptions[]={"None","Skill level","Time online","Skill or time (first reached)"};
    int mode=goalMode;
    if (ImGui::Combo("Finish training at",&mode,goalOptions,IM_ARRAYSIZE(goalOptions))) goalMode=mode;
    if (HasSkillGoal(mode)) {
        int skill=goalSkill,level=goalLevel;
        if (ImGui::Combo("Skill",&skill,goalSkillNames,IM_ARRAYSIZE(goalSkillNames))) goalSkill=skill;
        if (ImGui::InputInt("Target level",&level)) goalLevel=std::max(1,level);
    }
    if (HasTimeGoal(mode)) {
        int minutes=goalMinutes;
        if (ImGui::InputInt("Minutes online",&minutes)) goalMinutes=std::max(1,minutes);
        ImGui::TextDisabled("Observed this login: %llu min",onlineSeconds.load()/60);
    }
    ImGui::EndDisabled();
    if (logoutOwner) ImGui::TextWrapped("%s",TrainingLogoutStatus());
    ImGui::Separator();
    Interface::Section("Mother slime");
    const DWORD marked=markedSlimeId.load();
    const DWORD selected=MemDW(ADDR_ATTACK_ID);
    char targetName[33]{};
    const uintptr_t target=selected && selected!=marked ? LocateSlimeName(selected) : 0;
    const bool canMark=selected && (selected==marked ||
        (target && MemR(target,targetName,32) && !_stricmp(targetName,"Slime"))); 
    if (marked) ImGui::Text("Marked: [M] Slime  (ID %08X)",static_cast<unsigned>(marked));
    else ImGui::TextDisabled("Select the mother slime as your attack target.");
    ImGui::TextWrapped(marked ? "Mother protected. The trainer can attack other slimes." :
        "Mark the mother to protect her at any health.");
    static DWORD pressedSlime=0,pressedBy=0;
    ImGui::BeginDisabled(Paused() || (!canMark && !pressedSlime));
    const bool clicked=ImGui::Button("Mark selected slime");
    if (ImGui::IsItemActivated()) {
        pressedSlime=canMark ? selected : 0;
        pressedBy=GetLocalPlayerId();
    }
    if (clicked && pressedSlime)
        PostGameAction(WM_SLIME_MARK,pressedSlime,pressedBy);
    if (ImGui::IsItemDeactivated() || !ImGui::IsItemActive()) pressedSlime=0;
    ImGui::EndDisabled();
    ImGui::SameLine();
    ImGui::BeginDisabled(!marked || Paused());
    if (ImGui::Button("Clear mark")) PostGameAction(WM_SLIME_MARK,0,0);
    ImGui::EndDisabled();
    Interface::Section("Training spots");

    if (ImGui::BeginTable("Spot selection",3,ImGuiTableFlags_SizingFixedFit)) {
        auto spotRow=[&](const char* name,TrainSpot& spot) {
            ImGui::PushID(name);
            ImGui::TableNextColumn(); ImGui::AlignTextToFramePadding(); ImGui::TextUnformatted(name);
            ImGui::TableNextColumn(); ImGui::AlignTextToFramePadding();
            ImGui::TextColored(ImGui::ColorConvertU32ToFloat4(spot.set ? Interface::skill : Interface::muted),
                               "%s",spot.set ? "Set" : "Not set");
            ImGui::TableNextColumn();
            ImGui::BeginDisabled(tm || !characterOnline || px<=0 || py<=0 || pz<0 || pz>15);
            if (ImGui::Button("Use current tile")) {
                spot={px,py,pz,true};
                SetTrainingSpots(spots);
                Log(Area::Trainer, "%s set: (%d,%d,%d)",name,px,py,pz);
            }
            ImGui::EndDisabled();
            ImGui::PopID();
        };
        spotRow("Training spot",spots.training);
        spotRow("Lure spot",spots.lure);
        ImGui::EndTable();
    }

    ImGui::Separator();
    Interface::Section("Waiting times");
    const float labelWidth=ImGui::CalcTextSize("Before luring again").x+ImGui::GetStyle().ItemSpacing.x*2;
    const float inputWidth=ImGui::CalcTextSize("000").x+2*ImGui::GetStyle().FramePadding.x+
        2*(ImGui::GetFrameHeight()+ImGui::GetStyle().ItemInnerSpacing.x);
    auto waitTime=[&](const char* label,std::atomic<int>& milliseconds,int maxSeconds,const char* hint) {
        ImGui::PushID(label);
        const float start=ImGui::GetCursorPosX();
        const bool inlineInput=ImGui::GetContentRegionAvail().x>=labelWidth+inputWidth+
            ImGui::GetStyle().ItemSpacing.x+ImGui::CalcTextSize("seconds").x;
        ImGui::AlignTextToFramePadding();
        ImGui::TextUnformatted(label);
        ImGui::SetItemTooltip("%s",hint);
        if (inlineInput) ImGui::SameLine(start+labelWidth);
        int seconds=milliseconds.load()/1000;
        ImGui::SetNextItemWidth(inputWidth);
        if (ImGui::InputInt("##seconds",&seconds,1,10))
            milliseconds=std::clamp(seconds,1,maxSeconds)*1000;
        ImGui::SetItemTooltip("%s (%d to %d seconds)",hint,1,maxSeconds);
        ImGui::SameLine();
        ImGui::TextDisabled("seconds");
        ImGui::PopID();
    };
    waitTime("At the lure spot",g_lureWaitMs,120,"How long to wait for monsters before returning to the training spot.");
    waitTime("Before luring again",g_respawnWaitMs,300,"After returning, wait at the training spot before going out for more monsters.");

    ImGui::Separator();
    Interface::Section("Training status");
    if (!tm) ImGui::TextUnformatted("Trainer is off.");
    else if (!characterOnline) ImGui::TextUnformatted("Waiting for your character to log in.");
    else if (logoutOwner) ImGui::TextWrapped("%s",TrainingLogoutStatus());
    else if (pz!=spots.training.z) ImGui::TextWrapped("Go to the same floor as your training spot.");
    else {
        const auto phase=s_trainState.load();
        const int adjacent=g_adjacentTrainingTargets.load();
        const auto now=GetTickCount64();
        const bool atSpot=phase==TS_AT_ANCHOR || phase==TS_WAITING_RESPAWN;
        if (atSpot)
            ImGui::TextUnformatted(trainingBesideAnchor ? "Beside your training spot." : "At your training spot.");
        else ImGui::TextUnformatted(phase==TS_IDLE ? "Getting ready to train." : TrainStateName(phase));
        if (phase!=TS_IDLE) {
            if (adjacent>0) ImGui::TextWrapped("%d training monster%s within reach.",adjacent,adjacent==1 ? " is" : "s are");
            else if (g_monstersOnScreen>0) ImGui::TextWrapped("Training monsters are nearby, but none are next to you.");
            else ImGui::TextWrapped("No training monsters within reach.");
        }
        if (atSpot && adjacent<2) {
            ULONGLONG deadline=missingTargetDeadline.load();
            if (phase==TS_WAITING_RESPAWN) deadline=std::max(deadline,s_trainRespawnEnd.load());
            if (deadline>now) ImGui::TextWrapped("Heading to the lure spot in %llu s unless more monsters arrive.",(deadline-now+999)/1000);
        } else if (phase==TS_WAITING_AT_LURE) {
            const auto deadline=s_trainLureEnd.load();
            if (deadline>now) ImGui::TextWrapped("Returning to the training spot in %llu s, or sooner if two monsters come close.",(deadline-now+999)/1000);
        }
    }
}

static void DrawDiagnosticsPage() {
    ReadContainerSnapshotForUI();
    bool verbose = g_debugMode.load();
    if (Interface::Switch("Verbose logging and detailed probes", &verbose)) SetLoggedFlag(g_debugMode,verbose,"Verbose logging and detailed probes");

    static std::string overview;
    static ULONGLONG refreshedAt = 0;
    const bool copy = ImGui::Button("Copy debug report");
    const ULONGLONG now = GetTickCount64();
    if (copy || overview.empty() || now - refreshedAt >= 250 || ImGui::IsWindowAppearing()) {
        ScanDiagnostics scan;
        {
            std::lock_guard<std::mutex> lock(g_scanDiagnosticsMutex);
            scan = g_lastScan;
        }
        refreshedAt = GetTickCount64();
        const auto onOff = [](bool value) { return value ? "on" : "off"; };
        const DWORD hp=MemDW(ADDR_HP), maxHP=MemDW(ADDR_MAX_HP);
        const DWORD mana=MemDW(ADDR_MANA), maxMana=MemDW(ADDR_MAX_MANA);
        std::ostringstream report;
        report << FormatScanReport(scan, g_attack.load(), refreshedAt)
               << "Knightmare combat flag: " << onOff(g_inCombat.load())
               << "\nHP: " << hp << "/" << maxHP << "  Mana: " << mana << "/" << maxMana
               << "\nLooter: " << onOff(g_looterEnabled) << "  Container cache valid: " << onOff(g_cacheValid)
               << "\nHealer: " << onOff(g_autoHeal)
               << "\nAuto-eat: " << onOff(g_eat) << "  Mana trainer: " << onOff(g_mana)
               << "\nLight: " << onOff(g_light) << "  Anti-idle: " << onOff(g_idle)
               << "\nWalker: " << onOff(g_cavebot) << "  Training: " << onOff(g_trainingMode)
               << "\nVerbose logging: " << onOff(g_debugMode);
        overview = report.str();
    }
    if (ImGui::CollapsingHeader("Session report", ImGuiTreeNodeFlags_DefaultOpen)) ImGui::TextWrapped("%s",overview.c_str());
    const bool showAddresses = ImGui::CollapsingHeader("7.72 address readings");
    static std::string addressReadings;
    static ULONGLONG addressReadAt = 0;
    if (copy || (showAddresses && (addressReadings.empty() || now - addressReadAt >= 250))) {
        addressReadings = FormatAddressReadings();
        addressReadAt = now;
    }
    if (showAddresses) ImGui::TextUnformatted(addressReadings.c_str());
    if (ImGui::CollapsingHeader("Visible tile walkability")) DrawWalkabilityGrid();
    if (ImGui::CollapsingHeader("Tile inspector")) {
        static int direction = 1;
        static std::string capture;
        static TileHistory captureHistory;
        static const char* directions[] = { "Player tile", "North", "East", "South", "West" };
        static constexpr int dx[] = { 0, 0, 1, 0, -1 };
        static constexpr int dy[] = { 0, -1, 0, 1, 0 };
        if (ImGui::Combo("Tile", &direction, directions, IM_ARRAYSIZE(directions))) {
            capture.clear();
            captureHistory = {};
        }
        if (ImGui::Button("Capture tile"))
            capture = InspectTile(dx[direction], dy[direction], 0, false, captureHistory);
        if (!capture.empty()) ImGui::TextUnformatted(capture.c_str());
        if (!captureHistory.changes.empty())
            ImGui::TextColored(ImVec4(1, 0.85f, 0.4f, 1), "%s", captureHistory.changes.c_str());
    }
    if (copy) ImGui::SetClipboardText((overview + "\n\n" + addressReadings).c_str());
    // Debug probe â€” hidden unless debug mode is on
    if (verbose && ImGui::CollapsingHeader("Player and battle list details")) {
        ImGui::Separator();
        int  px = MemInt(ADDR_PLAYER_X);
        int  py = MemInt(ADDR_PLAYER_Y);
        int  pz = MemInt(ADDR_PLAYER_Z);
        const DWORD pid = GetLocalPlayerId();
        ImGui::TextDisabled("-- Memory Probe --");
        ImGui::TextDisabled("Player pos   : %d, %d, %d", px, py, pz);
        if (pid)
            ImGui::Text("Player ID: 0x%08lX", pid);
        else
            ImGui::TextDisabled("Player ID: unavailable");
        ImGui::TextDisabled("Cont cache   : %s", (bool)g_cacheValid ? "YES" : "NO");
        DWORD atkId = MemDW(ADDR_ATTACK_ID);
        ImGui::TextDisabled("Attack target: 0x%08X  (last=0x%08X)", atkId, g_lastTargetID);
        for (int _i = 0; _i < 5; _i++) {
            uintptr_t _na = BATTLELIST_START + (uintptr_t)(_i * BL_ENTRY_SIZE);
            DWORD _id = MemDW(_na - 4);
            int   _x = MemInt(_na + 32);
            int   _y = MemInt(_na + 36);
            int   _z = MemInt(_na + 40);
            BYTE  _hp = 0; MemR(_na + 128, &_hp, 1);
            ImGui::TextDisabled("BL[%d] 0x%08X  %d,%d,%d  hp=%d%%", _i, _id, _x, _y, _z, _hp);
        }
    }
        // Container cache diagnostics â€” debug only
        if (verbose && ImGui::CollapsingHeader("Container details")) {
            ImGui::Separator();
            ImGui::TextDisabled("-- Container Cache (cache=%s) --", (bool)g_cacheValid ? "OK" : "FAIL");
            {
                bool anySlot = false;
                for (int ci = 0; ci < CONTAINER_COUNT; ci++) {
                    BYTE* buf = g_ContainerCache + ci * CONTAINER_SIZE;
                    DWORD f0 = *(DWORD*)(buf + 0);
                    DWORD f4 = *(DWORD*)(buf + 4);
                    DWORD cnt = *(DWORD*)(buf + 56);
                    char  nm[33] = {}; memcpy(nm, buf + 16, 32);
                    if (f0 == 0 && f4 == 0 && cnt == 0 && nm[0] == '\0') continue;
                    anySlot = true;
                    bool isMCI = (ci == (int)g_mainContainerCI);
                    bool isGCI = (ci == (int)g_goldContainerCI);
                    ImGui::TextDisabled("[%d] open=%u type=%u cnt=%u '%s'%s%s",
                        ci, f0, f4, cnt, nm,
                        isMCI ? " [MAIN]" : "", isGCI ? " [GOLD]" : "");
                }
                if (!anySlot) ImGui::TextColored(ImVec4(1, 0.4f, 0.4f, 1), "All slots zero â€” cache empty or wrong address");
            }
            if (ImGui::Button("Dump Raw Bytes to Log")) {
                Log(Area::Diagnostics, "=== Container Cache Dump ===");
                Log(Area::Diagnostics, "CONTAINER_BASE=0x%08X  CONTAINER_SIZE=%d", (DWORD)ContainerTableAddress(), CONTAINER_SIZE);
                for (int ci = 0; ci < CONTAINER_COUNT; ci++) {
                    BYTE* buf = g_ContainerCache + ci * CONTAINER_SIZE;
                    DWORD f0 = *(DWORD*)(buf + 0);
                    DWORD f4 = *(DWORD*)(buf + 4);
                    DWORD f8 = *(DWORD*)(buf + 8);
                    DWORD f12 = *(DWORD*)(buf + 12);
                    DWORD f56 = *(DWORD*)(buf + 56);
                    DWORD f60 = *(DWORD*)(buf + 60);
                    // first 64 bytes as hex groups
                    char  hex[200] = {};
                    int   hpos = 0;
                    for (int b = 0; b < 64 && hpos < 190; b++)
                        hpos += snprintf(hex + hpos, sizeof(hex) - hpos, "%02X ", buf[b]);
                    char nm16[33] = {}; memcpy(nm16, buf + 16, 32);
                    char nm48[33] = {}; memcpy(nm48, buf + 48, 32);
                    Log(Area::Diagnostics, "CI=%d f0=%u f4=%u f8=%u f12=%u f56=%u f60=%u name@16='%s' name@48='%s'",
                        ci, f0, f4, f8, f12, f56, f60, nm16, nm48);
                    Log(Area::Diagnostics, "CI=%d bytes: %s", ci, hex);
                }
                Log(Area::Diagnostics, "=== End ===");
            }

        } // end if (g_debugMode) â€” container cache block
}

static void DrawLogPage() {
    static std::uint64_t revision = 0, clearedThrough = 0;
    static std::vector<Knightmare::LogRecord> recent, visible;
    static ImGuiTextFilter search;
    static int area = -1, severity = 0;
    static bool follow = true;

    const bool updated = sessionLog.Snapshot(revision, recent);
    bool changed = search.Draw("Search", 170);
    ImGui::SameLine();
    ImGui::SetNextItemWidth(135);
    if (ImGui::BeginCombo("##logArea", area < 0 ? "All features" : Knightmare::Name(static_cast<Area>(area)))) {
        for (int i = -1; i < static_cast<int>(Area::Count); ++i) {
            if (ImGui::Selectable(i < 0 ? "All features" : Knightmare::Name(static_cast<Area>(i)), area == i)) {
                area = i;
                changed = true;
            }
        }
        ImGui::EndCombo();
    }
    ImGui::SameLine();
    const char* levels[] = {"All events", "Warnings and errors", "Errors only", "Details only"};
    ImGui::SetNextItemWidth(160);
    changed |= ImGui::Combo("##logSeverity", &severity, levels, IM_ARRAYSIZE(levels));
    ImGui::Checkbox("Follow latest", &follow);
    ImGui::SameLine();
    bool verbose = g_debugMode.load();
    if (ImGui::Checkbox("Record details", &verbose))
        SetLoggedFlag(g_debugMode, verbose, "Verbose logging and detailed probes");
    if (ImGui::Button("Open log folder")) {
        const auto folder = LogFolder();
        if (reinterpret_cast<INT_PTR>(ShellExecuteW(g_hMain, L"open", folder.c_str(), nullptr, nullptr, SW_SHOWNORMAL)) <= 32)
            Log(Area::System, Severity::Warning, "Could not open the Logs folder.");
    }
    ImGui::SameLine();
    const bool copy = ImGui::Button("Copy shown");
    ImGui::SameLine();
    if (ImGui::Button("Clear view")) { clearedThrough = revision; changed = true; }

    if (updated || changed) {
        visible.clear();
        for (const auto& entry : recent) {
            if (entry->number <= clearedThrough || (area >= 0 && static_cast<int>(entry->area) != area)) continue;
            if (severity == 1 && entry->level != Severity::Warning && entry->level != Severity::Error) continue;
            if (severity == 2 && entry->level != Severity::Error) continue;
            if (severity == 3 && entry->level != Severity::Detail) continue;
            if (search.PassFilter(entry->line.c_str())) visible.push_back(entry);
        }
    }
    if (copy && !visible.empty()) {
        std::string lines;
        for (const auto& entry : visible) { lines += entry->line; lines += '\n'; }
        ImGui::SetClipboardText(lines.c_str());
    }
    ImGui::TextWrapped("%s  /  %zu events shown", sessionLog.FileStatus().c_str(), visible.size());
    if (ImGui::BeginChild("logscroll", ImVec2(0, 0), false, ImGuiWindowFlags_HorizontalScrollbar)) {
        const bool atBottom = ImGui::GetScrollY() >= ImGui::GetScrollMaxY() - 1;
        ImGui::PushFont(Interface::mono, 14);
        ImGuiListClipper clipper;
        clipper.Begin(static_cast<int>(visible.size()));
        while (clipper.Step()) {
            for (int i = clipper.DisplayStart; i < clipper.DisplayEnd; ++i) {
                const auto& entry = *visible[i];
                auto color = ImGui::GetStyleColorVec4(ImGuiCol_Text);
                if (entry.level == Severity::Warning) color = {0.91f, 0.73f, 0.43f, 1};
                else if (entry.level == Severity::Error) color = {0.98f, 0.55f, 0.50f, 1};
                else if (entry.level == Severity::Detail) color = ImGui::GetStyleColorVec4(ImGuiCol_TextDisabled);
                ImGui::PushStyleColor(ImGuiCol_Text, color);
                ImGui::TextUnformatted(entry.line.c_str());
                ImGui::PopStyleColor();
            }
        }
        ImGui::PopFont();
        if (follow && updated && atBottom && !visible.empty()) ImGui::SetScrollFromPosY(ImGui::GetCursorPosY(), 1);
    }
    ImGui::EndChild();
}



static void RenderOverlay(int& page) {

    ImGuiIO& io = ImGui::GetIO();
    ImGui::SetNextWindowSize(io.DisplaySize, ImGuiCond_Always);
    ImGui::SetNextWindowPos(ImVec2(0, 0), ImGuiCond_Always);

    ImGui::Begin("Knightmare", nullptr, ImGuiWindowFlags_NoDecoration | ImGuiWindowFlags_NoMove |
                                       ImGuiWindowFlags_NoSavedSettings | ImGuiWindowFlags_NoScrollWithMouse);
    DrawTitleBar();
    if (!settingsReady) {
        ImGui::TextDisabled("Loading settings...");
        ImGui::End();
        return;
    }
    if (miniWindow) {
        ImGui::PushStyleVar(ImGuiStyleVar_ItemSpacing,ImVec2(8,5));
        if (sessionMonitor) {
            if (compactMonitorHeight != CompactMonitorHeight()) OpenCompactView(true);
            DrawSessionMonitor();
        }
        else DrawSessionControls(false,true);
        ImGui::PopStyleVar();
        ImGui::End();
        return;
    }
    static int lastPage[] = {Interface::Overview, Interface::Combat, Interface::Looter, Interface::Healer, Interface::Misc, Interface::Walker, Interface::Training, Interface::Alarms, Interface::Notifications, Interface::LogPage};
    const char* workspaces[] = {"Overview","Combat","Looter","Healer","Utilities","Walker","Trainer","Alarms","Notifications","System"};
    for (int group=0; group<IM_ARRAYSIZE(workspaces); ++group) {
        if (group && (ImGui::GetItemRectMax().x + ImGui::CalcTextSize(workspaces[group]).x + 24 <= ImGui::GetWindowPos().x + ImGui::GetWindowContentRegionMax().x)) ImGui::SameLine(0,4);
        if (Interface::Tab(workspaces[group], Interface::Workspace(page)==group)) page=(group==Interface::Workspace(Interface::LogPage)) ? Interface::LogPage : lastPage[group];
    }
    ImGui::Separator();
    const int group=Interface::Workspace(page);
    lastPage[group]=page;
    ImGui::BeginGroup();
    const float footer = ImGui::GetFrameHeightWithSpacing() + ImGui::GetStyle().ItemSpacing.y;
    ImGui::PushID(page);
    const bool showControls=page==Interface::Overview;
    if (showControls)
        Interface::LevelBanner(g_level,g_levelPct,g_xpPerHour,MemDW(ADDR_CAPACITY),reinterpret_cast<ImTextureID>(overviewLandscape));
    const float bodyHeight = std::max(40.f, ImGui::GetContentRegionAvail().y - footer);
    const bool compactControls=io.DisplaySize.x<665;
    const float menuWidth=compactControls ? 102.f : 230.f;
    const float pageWidth=showControls ? std::max(1.f,ImGui::GetContentRegionAvail().x-menuWidth-ImGui::GetStyle().ItemSpacing.x) : 0.f;
    ImGui::BeginChild("Page surface", {pageWidth, bodyHeight}, ImGuiChildFlags_Borders, ImGuiWindowFlags_HorizontalScrollbar);
    ImGui::PushItemWidth(std::min(260.f, ImGui::GetContentRegionAvail().x * 0.54f));
    if (group == Interface::Workspace(Interface::Debug)) {
        for (int i : {Interface::LogPage, Interface::Debug}) {
            if (i!=Interface::LogPage) ImGui::SameLine(0,4);
            const char* label=Interface::pages[i];
            if (Interface::Tab(label,page==i)) page=lastPage[group]=i;
        }
    }
    ImGui::PushFont(Interface::heading, 36);
    ImGui::TextUnformatted(page == Interface::Walker ? "Route planner" :
                           page == Interface::Overview ? "Session overview" : Interface::pages[page]);
    ImGui::PopFont();
    if (page == Interface::Overview) DrawOverviewVitals(pageWidth, OverviewSnapshot());
    ImGui::Separator();

    ImGui::PushID(page);
    switch (page) {
    case Interface::Overview: DrawSessionSheet(OverviewSnapshot()); break;
    case Interface::Combat: DrawCombatPage(); break;
    case Interface::Looter: DrawLooterPage(); break;
    case Interface::Healer: DrawHealerPage(); break;
    case Interface::Alarms: DrawAlarmsPage(); break;
    case Interface::Notifications: DrawNotificationsPage(); break;
    case Interface::Misc: DrawUtilitiesPage(); break;
    case Interface::Walker: DrawWalkerPage(); break;
    case Interface::Training: DrawTrainerPage(); break;
    case Interface::Debug: DrawDiagnosticsPage(); break;
    case Interface::LogPage: DrawLogPage(); break;
    }
    ImGui::PopID();
    ImGui::PopItemWidth();
    ImGui::EndChild();
    ImGui::PopID();
    if (showControls) {
        ImGui::SameLine();
        ImGui::PushStyleVar(ImGuiStyleVar_WindowPadding,compactControls?ImVec2(5,8):ImVec2(10,12));
        ImGui::BeginChild("Session controls menu",{menuWidth,bodyHeight},ImGuiChildFlags_Borders);
        if (!compactControls) Interface::Section("Session controls");
        DrawSessionControls(compactControls);
        ImGui::EndChild();
        ImGui::PopStyleVar();
    }
    ImGui::AlignTextToFramePadding();
    ImGui::TextDisabled("%s  %s", Paused() ? "Paused" : "Session", SessionTimeText().c_str());
    ImGui::SameLine();
    const float buttonWidth = ImGui::CalcTextSize("Save As...").x + ImGui::CalcTextSize("Load...").x + 4 * ImGui::GetStyle().FramePadding.x + ImGui::GetStyle().ItemSpacing.x;
    ImGui::SetCursorPosX(std::max(ImGui::GetCursorPosX(), ImGui::GetWindowWidth()-ImGui::GetStyle().WindowPadding.x-buttonWidth));
    if (ImGui::Button("Save As...")) ChooseSettingsFile(true);
    ImGui::SameLine();
    if (ImGui::Button("Load...")) ChooseSettingsFile(false);
    ImGui::EndGroup();
    ImGui::End();
}

// ======================= DX11 BOILERPLATE =======================
static ID3D11ShaderResourceView* LoadOverviewLandscape(ID3D11Device* device) {
    HBITMAP bitmap=static_cast<HBITMAP>(LoadImageW(g_hModule,MAKEINTRESOURCEW(102),IMAGE_BITMAP,0,0,LR_CREATEDIBSECTION));
    if (!bitmap) return nullptr;
    BITMAP image{};
    GetObjectW(bitmap,sizeof(image),&image);
    ID3D11ShaderResourceView* view=nullptr;
    if (image.bmWidth==1536 && image.bmHeight==528) {
        BITMAPINFO info{};
        info.bmiHeader.biSize=sizeof(BITMAPINFOHEADER);
        info.bmiHeader.biWidth=image.bmWidth;
        info.bmiHeader.biHeight=-image.bmHeight;
        info.bmiHeader.biPlanes=1;
        info.bmiHeader.biBitCount=32;
        info.bmiHeader.biCompression=BI_RGB;
        std::vector<DWORD> pixels(image.bmWidth*image.bmHeight);
        HDC dc=CreateCompatibleDC(nullptr);
        int rows=dc ? GetDIBits(dc,bitmap,0,image.bmHeight,pixels.data(),&info,DIB_RGB_COLORS) : 0;
        if (dc) DeleteDC(dc);
        if (rows==image.bmHeight) {
            for (auto& pixel:pixels) pixel|=0xff000000;
            D3D11_TEXTURE2D_DESC desc{};
            desc.Width=image.bmWidth; desc.Height=image.bmHeight;
            desc.MipLevels=desc.ArraySize=desc.SampleDesc.Count=1;
            desc.Format=DXGI_FORMAT_B8G8R8A8_UNORM;
            desc.Usage=D3D11_USAGE_IMMUTABLE;
            desc.BindFlags=D3D11_BIND_SHADER_RESOURCE;
            D3D11_SUBRESOURCE_DATA data{pixels.data(),desc.Width*4,0};
            ID3D11Texture2D* texture=nullptr;
            if (SUCCEEDED(device->CreateTexture2D(&desc,&data,&texture))) {
                device->CreateShaderResourceView(texture,nullptr,&view);
                texture->Release();
            }
        }
    }
    DeleteObject(bitmap);
    return view;
}

bool CreateDeviceD3D(HWND hWnd) {
    DXGI_SWAP_CHAIN_DESC sd = {};
    sd.BufferCount = 2;
    sd.BufferDesc.Width = 0; sd.BufferDesc.Height = 0;
    sd.BufferDesc.Format = DXGI_FORMAT_R8G8B8A8_UNORM;
    sd.BufferDesc.RefreshRate.Numerator = 60; sd.BufferDesc.RefreshRate.Denominator = 1;
    sd.Flags = DXGI_SWAP_CHAIN_FLAG_ALLOW_MODE_SWITCH;
    sd.BufferUsage = DXGI_USAGE_RENDER_TARGET_OUTPUT;
    sd.OutputWindow = hWnd;
    sd.SampleDesc.Count = 1; sd.SampleDesc.Quality = 0;
    sd.Windowed = TRUE;
    sd.SwapEffect = DXGI_SWAP_EFFECT_DISCARD;

    UINT createFlags = 0;
    D3D_FEATURE_LEVEL featureLevel;
    const D3D_FEATURE_LEVEL levels[] = { D3D_FEATURE_LEVEL_11_0, D3D_FEATURE_LEVEL_10_0 };
    if (D3D11CreateDeviceAndSwapChain(NULL, D3D_DRIVER_TYPE_HARDWARE, NULL, createFlags,
        levels, 2, D3D11_SDK_VERSION, &sd,
        &g_pSwapChain, &g_pd3dDevice, &featureLevel, &g_pd3dDeviceContext) != S_OK)
        return false;
    if (FAILED(CreateRenderTarget())) return false;
    overviewLandscape=LoadOverviewLandscape(g_pd3dDevice);
    return true;
}

void CleanupDeviceD3D() {
    if (overviewLandscape) { overviewLandscape->Release(); overviewLandscape=nullptr; }
    CleanupRenderTarget();
    if (g_pSwapChain) { g_pSwapChain->Release();          g_pSwapChain = nullptr; }
    if (g_pd3dDeviceContext) { g_pd3dDeviceContext->Release();    g_pd3dDeviceContext = nullptr; }
    if (g_pd3dDevice) { g_pd3dDevice->Release();           g_pd3dDevice = nullptr; }
}

HRESULT CreateRenderTarget() {
    ID3D11Texture2D* backBuffer = nullptr;
    HRESULT result = g_pSwapChain->GetBuffer(0, IID_PPV_ARGS(&backBuffer));
    if (FAILED(result)) return result;
    result = g_pd3dDevice->CreateRenderTargetView(backBuffer, nullptr, &g_mainRenderTargetView);
    backBuffer->Release();
    return result;
}

void CleanupRenderTarget() {
    if (g_mainRenderTargetView) { g_mainRenderTargetView->Release(); g_mainRenderTargetView = nullptr; }
}

extern IMGUI_IMPL_API LRESULT ImGui_ImplWin32_WndProcHandler(HWND hWnd, UINT msg, WPARAM wParam, LPARAM lParam);

LRESULT WINAPI WndProc(HWND hWnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    if (msg == WM_HOTKEY && pauseHotkeyId && wParam == pauseHotkeyId) {
        ToggleMasterPause();
        return 0;
    }
    if (msg == WM_KEYDOWN && wParam == VK_PAUSE && !pauseHotkeyReady) {
        if (!(lParam & (1L << 30))) ToggleMasterPause();
        return 0;
    }
    if (ImGui_ImplWin32_WndProcHandler(hWnd, msg, wParam, lParam)) return true;
    switch (msg) {
    case WM_NCCALCSIZE:
        // Draw the overlay all the way to the outside of its resize frame.
        return 0;
    case WM_NCHITTEST: {
        POINT pt{GET_X_LPARAM(lParam),GET_Y_LPARAM(lParam)};
        ScreenToClient(hWnd,&pt);
        RECT bounds{};
        GetClientRect(hWnd,&bounds);
        if (!PtInRect(&bounds,pt)) return HTNOWHERE;
        if (!miniWindow && !IsZoomed(hWnd)) {
            const int grip=MulDiv(6,GetDpiForWindow(hWnd),96);
            const bool left=pt.x<grip, right=pt.x>=bounds.right-grip;
            const bool top=pt.y<grip, bottom=pt.y>=bounds.bottom-grip;
            if (top) return left ? HTTOPLEFT : right ? HTTOPRIGHT : HTTOP;
            if (bottom) return left ? HTBOTTOMLEFT : right ? HTBOTTOMRIGHT : HTBOTTOM;
            if (left) return HTLEFT;
            if (right) return HTRIGHT;
        }
        return PtInRect(&titleDragArea,pt) ? HTCAPTION : HTCLIENT;
    }
    case WM_NCLBUTTONDBLCLK:
        if (wParam==HTCAPTION) {
            if (miniWindow) ToggleMiniWindow();
            else ShowWindow(hWnd,IsZoomed(hWnd) ? SW_RESTORE : SW_MAXIMIZE);
            return 0;
        }
        break;
    case WM_CLOSE:
        g_uninjectRequest=true;
        return 0;
    case WM_SIZE:
        if (wParam == SIZE_MINIMIZED) return 0;
        g_ResizeWidth = LOWORD(lParam);
        g_ResizeHeight = HIWORD(lParam);
        return 0;
    case WM_SYSCOMMAND:
        if ((wParam & 0xFFF0) == SC_KEYMENU) return 0;
        break;
    case WM_DESTROY:
        PostQuitMessage(0);
        return 0;
    }
    return DefWindowProcW(hWnd, msg, wParam, lParam);
}

// ======================= GUI THREAD =======================
static DWORD WINAPI GuiThreadProc(LPVOID) {
    WNDCLASSEXW wc = { sizeof(wc), CS_CLASSDC | CS_DBLCLKS, WndProc, 0, 0,
                       GetModuleHandle(NULL), NULL, NULL, NULL, NULL,
                       L"KnightmareOverlay", NULL };
    RegisterClassExW(&wc);

    g_hMain = CreateWindowExW(
        WS_EX_TOPMOST | WS_EX_LAYERED | WS_EX_TOOLWINDOW,
        wc.lpszClassName, L"Knightmare",
        WS_POPUP | WS_THICKFRAME, 100, 100, std::min(1120,GetSystemMetrics(SM_CXSCREEN)-100), 720,
        NULL, NULL, wc.hInstance, NULL);

    if (!g_hMain) {
        Log(Area::System, Severity::Error, "Cannot create window (Windows error %lu).", GetLastError());
        UnregisterClassW(wc.lpszClassName, wc.hInstance);
        return 1;
    }
    const COLORREF borderColor=DWMWA_COLOR_NONE;
    DwmSetWindowAttribute(g_hMain,DWMWA_BORDER_COLOR,&borderColor,sizeof(borderColor));
    SetLayeredWindowAttributes(g_hMain, 0, 255, LWA_ALPHA);
    ShowWindow(g_hMain, SW_SHOW);
    UpdateWindow(g_hMain);

    if (!CreateDeviceD3D(g_hMain)) {
        Log(Area::System, Severity::Error, "Could not initialize the Direct3D interface.");
        CleanupDeviceD3D(); DestroyWindow(g_hMain); UnregisterClassW(wc.lpszClassName, wc.hInstance);
        return 1;
    }

    IMGUI_CHECKVERSION();
    ImGui::CreateContext();
    ImGuiIO& io = ImGui::GetIO();
    io.ConfigFlags |= ImGuiConfigFlags_NavEnableKeyboard;
    Interface::Configure();

    const bool win32Ready = ImGui_ImplWin32_Init(g_hMain);
    const bool dx11Ready = win32Ready && ImGui_ImplDX11_Init(g_pd3dDevice, g_pd3dDeviceContext);
    if (!dx11Ready) {
        Log(Area::System, Severity::Error, "ImGui backend initialization failed.");
        if (win32Ready) ImGui_ImplWin32_Shutdown();
        ImGui::DestroyContext();
        CleanupDeviceD3D();
        DestroyWindow(g_hMain);
        UnregisterClassW(wc.lpszClassName, wc.hInstance);
        return 1;
    }

    const ImVec4 clearColor = ImVec4(0.04f, 0.04f, 0.04f, 0.92f);

    pauseHotkeyId = GlobalAddAtomW(L"Knightmare.MasterPause.26B97800");
    pauseHotkeyReady = pauseHotkeyId && RegisterHotKey(g_hMain, pauseHotkeyId, MOD_NOREPEAT, VK_PAUSE);
    if (!pauseHotkeyReady) Log(Area::Controls, Severity::Warning, "Global Pause unavailable. Use Pause in Knightmare or the game window.");
    std::thread notifications(NotificationWorker,g_hMain);
    MSG msg;
    int page = Interface::Overview;
    while (g_running && !g_uninjectRequest) {
        while (PeekMessage(&msg, NULL, 0U, 0U, PM_REMOVE)) {
            TranslateMessage(&msg); DispatchMessage(&msg);
            if (msg.message == WM_QUIT) goto cleanup;
        }
        if (g_SwapChainOccluded && g_pSwapChain->Present(0, DXGI_PRESENT_TEST) == DXGI_STATUS_OCCLUDED) {
            Sleep(10); continue;
        }
        g_SwapChainOccluded = false;
        if (g_ResizeWidth != 0 && g_ResizeHeight != 0) {
            g_pd3dDeviceContext->OMSetRenderTargets(0, nullptr, nullptr);
            CleanupRenderTarget();
            HRESULT resize = g_pSwapChain->ResizeBuffers(0, g_ResizeWidth, g_ResizeHeight, DXGI_FORMAT_UNKNOWN, 0);
            g_ResizeWidth = g_ResizeHeight = 0;
            if (FAILED(resize)) Log(Area::System, Severity::Error, "ResizeBuffers failed (0x%08lX).", static_cast<unsigned long>(resize));
            // A failed resize may leave the previous buffer available.
            HRESULT target = CreateRenderTarget();
            if (FAILED(target)) {
                Log(Area::System, Severity::Error, "Cannot restore render target (0x%08lX).", static_cast<unsigned long>(target));
                break;
            }
        }

        ImGui_ImplDX11_NewFrame();
        ImGui_ImplWin32_NewFrame();
        ImGui::NewFrame();

        RenderOverlay(page);

        ImGui::Render();
        const float cc[4] = { clearColor.x, clearColor.y, clearColor.z, clearColor.w };
        g_pd3dDeviceContext->OMSetRenderTargets(1, &g_mainRenderTargetView, NULL);
        g_pd3dDeviceContext->ClearRenderTargetView(g_mainRenderTargetView, cc);
        ImGui_ImplDX11_RenderDrawData(ImGui::GetDrawData());

        HRESULT hr = g_pSwapChain->Present(1, 0);
        if (FAILED(hr)) {
            Log(Area::System, Severity::Error, "Present failed (0x%08lX).", static_cast<unsigned long>(hr));
            break;
        }
        g_SwapChainOccluded = (hr == DXGI_STATUS_OCCLUDED);
    }

cleanup:
    if (pauseHotkeyReady.exchange(false)) UnregisterHotKey(g_hMain, pauseHotkeyId);
    if (pauseHotkeyId) { GlobalDeleteAtom(pauseHotkeyId); pauseHotkeyId = 0; }
    { std::lock_guard<std::mutex> lock(alarmMutex); stopNotifications=true; }
    alarmWake.notify_one();
    notifications.join();
    {
        auto icon=AlarmIcon(g_hMain);
        Shell_NotifyIconW(NIM_DELETE,&icon);
    }
    ImGui_ImplDX11_Shutdown();
    ImGui_ImplWin32_Shutdown();
    ImGui::DestroyContext();
    CleanupDeviceD3D();
    DestroyWindow(g_hMain);
    UnregisterClassW(wc.lpszClassName, wc.hInstance);
    return 0;
}

// ======================= DLLMAIN =======================
BOOL APIENTRY DllMain(HMODULE hMod, DWORD reason, LPVOID) {
    if (reason == DLL_PROCESS_ATTACH) {
        DisableThreadLibraryCalls(hMod);
        g_hModule = hMod;
        // Resolve the DLL's own directory so file I/O always lands next to the DLL,
        // not in Tibia's working directory.
        char dllPath[MAX_PATH] = {};
        GetModuleFileNameA(hMod, dllPath, MAX_PATH);
        std::string s = dllPath;
        size_t last = s.find_last_of("\\/");
        g_dllDir = (last != std::string::npos) ? s.substr(0, last + 1) : "";
        g_running = true;
        HANDLE worker=CreateThread(NULL,0,BotThreadProc,NULL,0,NULL);
        if (!worker) return FALSE;
        CloseHandle(worker);
    }
    else if (reason == DLL_PROCESS_DETACH) {
        g_running = false;
    }
    return TRUE;
}
