#pragma once
#include <cmath>

namespace Interface {
static ImFont* heading;
static ImFont* mono;
enum Page { Combat, Looter, Healer, Misc, Walker, Training, Debug, LogPage, Overview, Alarms };
static constexpr const char* pages[] = {"Combat", "Looter", "Healer", "Utilities", "Walker", "Trainer", "Diagnostics", "Logs", "Overview", "Alarms"};

constexpr ImU32 ColorRgb(unsigned hex) {
    return IM_COL32((hex >> 16) & 255, (hex >> 8) & 255, hex & 255, 255);
}
constexpr ImU32 gold = ColorRgb(0xe4bf79), ivory = ColorRgb(0xf1e8d6), muted = ColorRgb(0xc1b7a5);
constexpr ImU32 stone = ColorRgb(0x333437), deep = ColorRgb(0x202124), edge = ColorRgb(0x55504a);
constexpr ImU32 raised = ColorRgb(0x46423c), wine = ColorRgb(0x663937), brass = ColorRgb(0x967443);
constexpr ImU32 health = ColorRgb(0xd9695f), mana = ColorRgb(0x669ed8), skill = ColorRgb(0x85ab80);

static ImU32 Blend(ImU32 a, ImU32 b, float t) {
    const auto x = ImGui::ColorConvertU32ToFloat4(a), y = ImGui::ColorConvertU32ToFloat4(b);
    return ImGui::ColorConvertFloat4ToU32({x.x+(y.x-x.x)*t, x.y+(y.y-x.y)*t,
                                          x.z+(y.z-x.z)*t, x.w+(y.w-x.w)*t});
}

// ImGui IDs scope each transition to its widget, including repeated rows on different pages.
static float Transition(ImGuiID id, float target) {
    auto* storage = ImGui::GetStateStorage();
    float previous = storage->GetFloat(id, -1.f);
    if (previous < 0.f) {
        storage->SetFloat(id, target);
        return target;
    }
    if (previous == target) return target;
    float t = 1.f - std::exp(-17.f * ImGui::GetIO().DeltaTime);
    float next = previous + (target - previous) * t;
    if (std::abs(target-next) < 0.001f) next = target;
    storage->SetFloat(id,next);
    return next;
}
static float Hover() {
    return Transition(ImGui::GetItemID(), ImGui::IsItemHovered() || (ImGui::GetIO().NavVisible && ImGui::IsItemFocused()) ? 1.f : 0.f);
}
static void Configure() {
    auto& s = ImGui::GetStyle();
    ImGui::StyleColorsDark();
    s.FontSizeBase = 16;
    s.WindowPadding = {20,16}; s.FramePadding = {12,7}; s.ItemSpacing = {8,9};
    s.ItemInnerSpacing = {6,4}; s.CellPadding = {8,4}; s.ScrollbarSize = 10;
    s.WindowRounding = 2; s.ChildRounding = 3; s.FrameRounding = 2; s.PopupRounding = 3;
    s.ScrollbarRounding = 2; s.GrabRounding = 1; s.TabRounding = 2;
    s.FrameBorderSize = 1; s.ChildBorderSize = 1; s.PopupBorderSize = 1;
    auto set = [&](ImU32 color, std::initializer_list<ImGuiCol> roles) {
        for (auto role : roles) s.Colors[role] = ImGui::ColorConvertU32ToFloat4(color);
    };
    set(ivory,{ImGuiCol_Text}); set(muted,{ImGuiCol_TextDisabled});
    set(ColorRgb(0x1b1c1e),{ImGuiCol_WindowBg,ImGuiCol_ScrollbarBg,ImGuiCol_TitleBgCollapsed});
    set(ColorRgb(0x28292b),{ImGuiCol_ChildBg,ImGuiCol_MenuBarBg,ImGuiCol_TabDimmed});
    set(stone,{ImGuiCol_PopupBg,ImGuiCol_Tab,ImGuiCol_TitleBg});
    set(edge,{ImGuiCol_Border,ImGuiCol_Separator,ImGuiCol_TableBorderStrong,ImGuiCol_ScrollbarGrab});
    set(ColorRgb(0x3b3a39),{ImGuiCol_TableBorderLight,ImGuiCol_TreeLines});
    set(deep,{ImGuiCol_FrameBg}); set(raised,{ImGuiCol_FrameBgHovered,ImGuiCol_Button,ImGuiCol_TableHeaderBg});
    set(ColorRgb(0x544b40),{ImGuiCol_FrameBgActive,ImGuiCol_HeaderHovered,ImGuiCol_TabHovered});
    set(ColorRgb(0x62543f),{ImGuiCol_ButtonHovered,ImGuiCol_ScrollbarGrabHovered});
    set(wine,{ImGuiCol_TitleBgActive,ImGuiCol_Header,ImGuiCol_TabSelected,ImGuiCol_TabDimmedSelected,ImGuiCol_ButtonActive});
    set(ColorRgb(0x784644),{ImGuiCol_HeaderActive,ImGuiCol_TextSelectedBg});
    set(brass,{ImGuiCol_SliderGrab,ImGuiCol_SeparatorHovered,ImGuiCol_ResizeGrip,ImGuiCol_TabDimmedSelectedOverline});
    set(gold,{ImGuiCol_CheckMark,ImGuiCol_NavCursor,ImGuiCol_SliderGrabActive,ImGuiCol_TabSelectedOverline,
              ImGuiCol_SeparatorActive,ImGuiCol_DragDropTarget,ImGuiCol_InputTextCursor,ImGuiCol_ResizeGripHovered,
              ImGuiCol_ResizeGripActive,ImGuiCol_ScrollbarGrabActive,ImGuiCol_PlotHistogram,ImGuiCol_TextLink});
    set(IM_COL32(218,184,123,13),{ImGuiCol_TableRowBgAlt});
    set(IM_COL32(218,184,123,36),{ImGuiCol_DragDropTargetBg});
    wchar_t win[MAX_PATH]{};
    if (GetWindowsDirectoryW(win, MAX_PATH)) {
        auto font = [&](const wchar_t* name, float size) -> ImFont* {
            std::wstring path = std::wstring(win) + L"\\Fonts\\" + name;
            if (GetFileAttributesW(path.c_str()) == INVALID_FILE_ATTRIBUTES) return nullptr;
            char filename[MAX_PATH * 3]{};
            if (!WideCharToMultiByte(CP_UTF8, 0, path.c_str(), -1, filename, sizeof(filename), nullptr, nullptr)) return nullptr;
            return ImGui::GetIO().Fonts->AddFontFromFileTTF(filename, size);
        };
        auto& io = ImGui::GetIO();
        io.FontDefault = font(L"segoeui.ttf", 16);
        if (!io.FontDefault) io.FontDefault = io.Fonts->AddFontDefault();
        heading = font(L"georgia.ttf", 20);
        mono = font(L"consola.ttf", 14);
    }
}

static void Panel(ImDrawList* d, ImVec2 p, ImVec2 end, ImU32 fill, ImU32 rim = edge) {
    d->AddRectFilledMultiColor(p,end,Blend(fill,ivory,.035f),Blend(fill,ivory,.035f),fill,fill);
    d->AddRect(p,end,rim,2);
    d->AddLine({p.x+2,p.y+1},{end.x-2,p.y+1},IM_COL32(245,232,205,17));
}
static void Diamond(ImDrawList* d, ImVec2 p, float r, ImU32 c) {
    d->AddQuadFilled({p.x,p.y-r},{p.x+r,p.y},{p.x,p.y+r},{p.x-r,p.y},c);
}
static void Brand() {
    auto p=ImGui::GetCursorScreenPos(); auto* d=ImGui::GetWindowDrawList();
    auto point=[&](float x,float y){return ImVec2{p.x+x,p.y+y};};
    const ImVec2 shield[]={point(2,2),point(33,2),point(31,22),point(25,29),point(17,34),point(9,29),point(4,22)};
    d->AddConvexPolyFilled(shield,IM_ARRAYSIZE(shield),wine);
    d->AddPolyline(shield,IM_ARRAYSIZE(shield),gold,ImDrawFlags_Closed,1.5f);
    d->AddQuadFilled(point(17,27),point(14,22),point(14,13),point(17,13),ColorRgb(0xa7a69b));
    d->AddQuadFilled(point(17,27),point(17,13),point(20,13),point(20,22),ivory);
    d->AddRectFilled(point(16,6),point(19,12),ColorRgb(0xcd9c55));
    d->AddRectFilled(point(10,11),point(25,14),gold);
    Diamond(d,point(17.5f,5.5f),2.3f,gold);
    ImGui::Dummy({35,35}); ImGui::SameLine(0,10);
    ImGui::PushFont(heading,26); ImGui::PushStyleColor(ImGuiCol_Text,gold);
    ImGui::TextUnformatted("Knightmare"); ImGui::PopStyleColor(); ImGui::PopFont();
}

// Original inventory sprites use an outline and four shades, from shadow to highlight.
static void NavIcon(ImDrawList* d,ImVec2 center,int page) {
    struct Sprite { const char* rows[12]; ImU32 shadow,body,light; };
    static constexpr Sprite sprites[] = {
        {{".........###","........#hl#",".......#hlb#","......#hlb#.",".....#hlb#..","..##.hlb#...","..hbhlb#....","...hhb#.....","...bhhb#....","..bb#.hb#...",".hb#...##...","###........."},ColorRgb(0x986433),ColorRgb(0xa5adb3),ColorRgb(0xf5e9c6)},
        {{"............","....####....","...#lhhb#...","..##bbbb##..",".#hhlllllb#.","#hlbbbbbbhb#","#hhhlllhhhb#","#bblhhlbbbb#","#bblhhlbbbs#","#hbbllbbbbs#",".#hbbbbbbs#.","..########.."},ColorRgb(0x784d31),ColorRgb(0xb07e49),ColorRgb(0xf2c379)},
        {{"....####....","....#bb#....","....#ll#....","....#hh#....","...#lbbh#...","..#lhssbh#..",".#hhlbbbbb#.",".#lhbbssbb#.",".#lhbbbbbs#.",".#hbbbbbbs#.","..#bbssbs#..","...######..."},ColorRgb(0x81373c),ColorRgb(0xd05c59),ColorRgb(0xf6ceaa)},
        {{".....##.....","....#lh#....","...#lhhb#...","..#lhbbh#...","..#hblbbh#..","...#hbbbh#..","....#bbb#...",".....#h#....",".....#b#....",".....#h#....",".....#b#....",".....##....."},ColorRgb(0x9d4a33),ColorRgb(0xe1984c),ColorRgb(0xffdb83)},
        {{"....####....","....#hh#....","..##hllh##..",".#bbhllhbb#.","#bbblhhbbbb#","#hbblhbbbbs#","#hbbhlbbbbs#","#hblhhbbbbs#",".#blhhbbbs#.","..##hbb###..","....####....","............"},ColorRgb(0x785e38),ColorRgb(0xb39761),ColorRgb(0xcde0d9)},
        {{".##########.",".#hhllhhhb#.",".#hbbllbbb#.",".#hbbllbbs#.",".#hlllllls#.",".#hbbllbbs#.","..#hbllbs#..","..#hbllbs#..","...#blls#...","....#bh#....",".....##.....","............"},ColorRgb(0x635241),ColorRgb(0x9e6652),ColorRgb(0xe6c485)}
    };
    if (page < Combat || page > Training) return;
    const auto& sprite = sprites[page];
    const ImVec2 origin{std::floor(center.x)-12,std::floor(center.y)-12};
    for (int y=0;y<12;++y) {
        const char* row=sprite.rows[y];
        for (int x=0;row[x];) {
            char ink=row[x]; int start=x++;
            while (row[x]==ink) ++x;
            if (ink=='.') continue;
            ImU32 color=ink=='#'?ColorRgb(0x1b191a):ink=='s'?sprite.shadow:ink=='b'?sprite.body:
                        ink=='h'?Blend(sprite.body,sprite.light,.46f):sprite.light;
            d->AddRectFilled({origin.x+start*2,origin.y+y*2},{origin.x+x*2,origin.y+(y+1)*2},color);
        }
    }
}
static int Workspace(int page) {
    if (page == Overview) return 0;
    if (page == Combat) return 1;
    if (page == Looter) return 2;
    if (page == Healer) return 3;
    if (page == Walker) return 5;
    if (page == Training) return 6;
    if (page == Alarms) return 7;
    if (page == Debug || page == LogPage) return 8;
    return 4;
}
static bool Tab(const char* label,bool selected) {
    auto p=ImGui::GetCursorScreenPos(), size=ImGui::CalcTextSize(label);
    float w=size.x+20;
    bool clicked=ImGui::InvisibleButton(label,{w,32},ImGuiButtonFlags_EnableNav);
    auto* d=ImGui::GetWindowDrawList();
    float hover=Hover();
    if (selected || hover>0.f) {
        ImU32 fill=selected?Blend(wine,raised,hover*.35f):Blend(ColorRgb(0x1b1c1e),raised,hover);
        Panel(d,p,{p.x+w,p.y+32},fill,selected?brass:Blend(fill,edge,hover));
    }
    d->AddText({p.x+10,p.y+(32-size.y)/2},selected?ivory:Blend(muted,ivory,hover),label);
    if (selected) d->AddLine({p.x+6,p.y+30},{p.x+w-6,p.y+30},gold,2);
    return clicked;
}
static void Section(const char* title) {
    ImGui::Spacing();
    ImGui::PushFont(heading,20); ImGui::PushStyleColor(ImGuiCol_Text,gold);
    ImGui::TextUnformatted(title); ImGui::PopStyleColor(); ImGui::PopFont();
    auto end=ImGui::GetItemRectMax(); float x=ImGui::GetCursorScreenPos().x + ImGui::GetContentRegionAvail().x;
    if (x>end.x+22) {
        float y=(ImGui::GetItemRectMin().y+end.y)/2;
        auto* d=ImGui::GetWindowDrawList();
        Diamond(d,{end.x+10,y},2,brass); d->AddLine({end.x+13,y},{x,y},edge);
    }
}
static bool ModuleCard(int page,const char* status,bool compact,bool active,bool disabled) {
    auto p=ImGui::GetCursorScreenPos(); float w=std::max(26.f,ImGui::GetContentRegionAvail().x), h=compact?40.f:68.f;
    bool pressed=ImGui::InvisibleButton(pages[page],{w,h},ImGuiButtonFlags_EnableNav);
    auto* d=ImGui::GetWindowDrawList(); float t=Hover();
    const float enabled = Transition(ImGui::GetID("##card enabled"), active ? 1.f : 0.f);
    const ImU32 forest = Blend(ColorRgb(0x294e3a), ColorRgb(0x365e45), t);
    const ImU32 rim = Blend(Blend(edge,brass,t), ColorRgb(0x819e70), enabled);
    Panel(d,p,{p.x+w,p.y+h},Blend(Blend(stone,raised,t),forest,enabled),rim);
    if (active) d->AddRectFilled({p.x+1,p.y+2},{p.x+4,p.y+h-2},gold);
    ImVec2 c{compact?p.x+w/2:p.x+24,p.y+h/2};
    Panel(d,{c.x-16,c.y-16},{c.x+16,c.y+16},deep,Blend(edge,brass,t));
    NavIcon(d,c,page);
    if (!compact) {
        d->PushClipRect({p.x+48,p.y},{p.x+w-5,p.y+h},true);
        d->AddText({p.x+48,p.y+12},ivory,pages[page]);
        d->AddText({p.x+48,p.y+36},muted,status); d->PopClipRect();
    }
    if (disabled) d->AddRectFilled(p,{p.x+w,p.y+h},IM_COL32(22,22,22,110),2);
    if (page==Misc) d->AddTriangleFilled({p.x+w-17,p.y+9},{p.x+w-9,p.y+9},{p.x+w-13,p.y+14},gold);
    if (compact || ImGui::CalcTextSize(status).x>w-53) ImGui::SetItemTooltip("%s: %s",pages[page],status);
    return pressed;
}

// Ink illustration in a 220 x 90 view. It occupies spare parchment between the statistics and seal.
static void Castle(ImDrawList* d, ImVec2 origin,float scale) {
    auto pt=[&](float x,float y){return ImVec2{origin.x+x*scale,origin.y+y*scale};};
    const ImU32 haze=ColorRgb(0xbea77a), ridge=ColorRgb(0xaf976e), hill=ColorRgb(0x857b5a), pine=ColorRgb(0x5f624b);
    const ImU32 wall=ColorRgb(0xc4a87b), shadow=ColorRgb(0x927954), ink=ColorRgb(0x685d46);
    auto line=[&](float x,float y,float u,float v,ImU32 c){d->AddLine(pt(x,y),pt(u,v),c,std::max(1.f,scale));};
    auto rect=[&](float x,float y,float w,float h,ImU32 c){d->AddRectFilled(pt(x,y),pt(x+w,y+h),c);};
    auto tri=[&](float x,float y,float u,float v,float a,float b,ImU32 c){d->AddTriangleFilled(pt(x,y),pt(u,v),pt(a,b),c);};
    d->AddCircle(pt(169,21),13*scale,haze,32);
    for (int i=0;i<3;++i) line(19+i*5.f,26+i*3.f,58-i*2.f,26+i*3.f,haze);
    const ImVec2 peaks[]={{0,66},{25,48},{34,52},{57,23},{82,49},{98,36},{131,62},{157,42},{167,47},{187,28},{220,62}};
    for (int i=1;i<IM_ARRAYSIZE(peaks);++i) {
        auto a=peaks[i-1], b=peaks[i];
        d->AddQuadFilled(pt(a.x,a.y),pt(b.x,b.y),pt(b.x,78),pt(a.x,78),haze);
        line(a.x,a.y,b.x,b.y,ridge);
    }
    tri(34,58,57,23,50,46,ridge); tri(75,59,98,36,91,51,ridge); tri(163,57,187,28,180,47,ridge);
    for (int i=0;i<4;++i) line(58+i*3.f,30+i*3.f,62+i*4.f,39+i*4.f,ridge);
    auto tower=[&](float x,float y,float w,float base){
        rect(x,y,w,base-y,wall); rect(x+w*.65f,y,w*.35f,base-y,shadow);
        line(x,y,x,base,ink); rect(x-1,y,w+2,3,shadow);
        tri(x-3,y,x+w/2,y-12,x+w+3,y,ColorRgb(0x845f4b));
        tri(x+w/2,y-12,x+w+3,y,x+w*.6f,y,ColorRgb(0x694e41));
        rect(x+w*.37f,y+6,2,5,ink); rect(x+w*.37f,y+19,2,4,ink);
    };
    tower(119,39,20,74);
    line(129,27,129,8,ink); tri(129,8,147,10,129,15,ColorRgb(0x985d44));
    rect(94,57,65,19,wall); rect(94,56,65,3,shadow);
    for (int i=0;i<11;++i) rect(94+i*6.f,53,4,5,wall);
    for (int i=0;i<3;++i) for(int j=0;j<5;++j) rect(102+j*10.f+(i%2)*3,61+i*4.f,4,1,shadow);
    d->AddCircleFilled(pt(129,68),5*scale,ink); rect(124,68,10,8,ink);
    tower(90,48,15,76); tower(151,46,16,76);
    auto fir=[&](float x,float base,float h,ImU32 foliage){
        rect(x-1,base-h*.28f,2,h*.28f,foliage);
        for (int i=0;i<3;++i) {
            float y=base-h+i*h*.19f, r=h*(.12f+i*.035f);
            tri(x,y,x+r,y+h*.48f,x-r,y+h*.48f,foliage);
        }
    };
    for (int i=0;i<9;++i) fir(10+i*9.f,76-(i%3)*2.f,12.f+static_cast<float>((i*7)%17),hill);
    for (int i=0;i<7;++i) fir(166+i*8.f,77-(i%2)*2.f,16.f+static_cast<float>((i*11)%20),pine);
    line(0,77,39,75,hill); line(39,75,81,79,hill); line(81,79,116,75,hill);
    line(139,76,163,78,hill); line(163,78,219,75,hill);
    line(127,75,117,80,shadow); line(117,80,143,83,shadow); line(143,83,110,89,shadow);
}
static void LevelBanner(int level,int progress,int xpRate,unsigned capacity) {
    auto p=ImGui::GetCursorScreenPos(); float w=ImGui::GetContentRegionAvail().x, h=120;
    auto* d=ImGui::GetWindowDrawList();
    d->PushClipRect(p,{p.x+w,p.y+h},true);
    d->AddRectFilledMultiColor(p,{p.x+w,p.y+h},ColorRgb(0xeedeb7),ColorRgb(0xd6bd90),ColorRgb(0xc6ad7f),ColorRgb(0xe4cda6));
    const ImU32 ink=ColorRgb(0x433625), trim=ColorRgb(0x987a4f);
    // Broken horizontal fibers keep the parchment quiet behind the live values.
    for (int i=0;i<static_cast<int>(w*.24f);++i) {
        float x=p.x+6.f+std::fmod(i*71.3f,std::max(1.f,w-12.f));
        float y=p.y+7.f+std::fmod(i*37.7f,h-14.f);
        d->AddLine({x,y},{x+2.f+i%4,y},IM_COL32(95,67,36,12));
    }
    d->AddRect(p,{p.x+w,p.y+h},trim,2);
    d->AddRect({p.x+4,p.y+4},{p.x+w-4,p.y+h-4},ColorRgb(0xbfa478));
    char stats[96]; snprintf(stats,sizeof(stats),"%d XP / hour     %u capacity",xpRate,capacity);
    const float statsWidth=ImGui::CalcTextSize(stats).x;
    const float artLeft=p.x+25+statsWidth, artRight=p.x+w-119;
    const float scale=std::min(1.14f,(artRight-artLeft)/220.f);
    if (scale>=.58f) Castle(d,{(artLeft+artRight-220*scale)/2,p.y+(h-90*scale)/2},scale);
    auto font=heading?heading:ImGui::GetFont();
    const int pct=std::clamp(progress,0,100);
    bool seal=w>=190;
    d->PushClipRect(p,{p.x+w-(seal?101.f:8.f),p.y+h},true);
    d->AddText(font,17,{p.x+18,p.y+12},ink,"Character level");
    d->AddText(font,48,{p.x+16,p.y+32},ink,std::to_string(level).c_str());
    if (seal && statsWidth>w-121)
        snprintf(stats,sizeof(stats),"%d XP / hour\n%u capacity",xpRate,capacity);
    d->AddText({p.x+18,p.y+(strchr(stats,'\n')?79.f:89.f)},ink,stats);
    d->PopClipRect();
    if (seal) {
        ImVec2 c{p.x+w-56,p.y+60};
        d->AddCircleFilled(c,37,ColorRgb(0x4c4034),64); d->AddCircle(c,39,trim,64,1);
        d->AddCircle(c,32,ColorRgb(0x76644b),64,3);
        float fill=Transition(ImGui::GetID("##level fill"),pct/100.f);
        if (fill>.001f) {
            d->PathArcTo(c,32,-1.5708f,-1.5708f+6.2832f*fill,64);
            d->PathStroke(gold,0,3);
        }
        for(ImVec2 offset: {ImVec2{0,-41},ImVec2{41,0},ImVec2{0,41},ImVec2{-41,0}})
            Diamond(d,{c.x+offset.x,c.y+offset.y},3,trim);
        std::string percent=std::to_string(pct)+"%";
        auto s=font->CalcTextSizeA(18,100,0,percent.c_str());
        d->AddText(font,18,{c.x-s.x/2,c.y-s.y/2},ivory,percent.c_str());
    }
    d->PopClipRect(); ImGui::Dummy({w,h});
}
static bool Switch(const char* label,bool* value) {
    auto p=ImGui::GetCursorScreenPos(); float w=ImGui::GetContentRegionAvail().x, h=43;
    ImGui::PushID(label);
    float state=Transition(ImGui::GetID("##position"),*value?1.f:0.f);
    bool changed=ImGui::InvisibleButton("##toggle",{w,h},ImGuiButtonFlags_EnableNav);
    if (changed) *value=!*value;
    auto* d=ImGui::GetWindowDrawList();
    auto tint=[](ImU32 color){return ImGui::GetColorU32(color);};
    float hover=Hover();
    Panel(d,p,{p.x+w,p.y+h},tint(Blend(stone,raised,hover)),tint(Blend(edge,brass,hover)));
    float right=p.x+w-13, y=p.y+h/2;
    Panel(d,{right-36,y-9},{right,y+9},tint(Blend(deep,ColorRgb(0x4b644b),state)),tint(Blend(edge,brass,state)));
    float x=right-27+18*state;
    d->AddRectFilled({x-6,y-6},{x+6,y+6},tint(Blend(muted,gold,state)),1);
    d->PushClipRect(p,{right-41,p.y+h},true); d->AddText({p.x+13,y-ImGui::GetFontSize()/2},tint(ivory),label); d->PopClipRect();
    ImGui::PopID(); return changed;
}
static void Metric(const char* label,const char* value,float ratio,ImU32 accent) {
    ImGui::TableNextColumn();
    auto p=ImGui::GetCursorScreenPos(); float w=std::max(1.f,ImGui::GetContentRegionAvail().x);
    auto* d=ImGui::GetWindowDrawList();
    const bool singleColumn = ImGui::TableGetColumnCount()==1;
    const float height = singleColumn ? 49.f : 80.f;
    Panel(d,p,{p.x+w,p.y+height},stone);
    d->PushClipRect(p,{p.x+w,p.y+height},true);
    d->AddText({p.x+11,p.y+8},muted,label);
    auto font=ImGui::GetFont();
    float size=singleColumn?18.f:22.f;
    float natural=font->CalcTextSizeA(size,FLT_MAX,0,value).x;
    float valueSpace=singleColumn ? w-ImGui::CalcTextSize(label).x-33 : w-20;
    if (natural>0) size=std::clamp(size*valueSpace/natural,13.f,size);
    float valueX=singleColumn ? w-11-font->CalcTextSizeA(size,FLT_MAX,0,value).x : 10.f;
    d->AddText(font,size,{p.x+valueX,p.y+(singleColumn?7.f:28.f)},ivory,value);
    float bar=std::max(0.f,w-22);
    float fill=Transition(ImGui::GetID(label),std::clamp(ratio,0.f,1.f));
    d->AddRectFilled({p.x+11,p.y+height-17},{p.x+11+bar,p.y+height-11},deep);
    if (fill>0 && bar>0) {
        ImU32 top=Blend(accent,ivory,.18f);
        d->AddRectFilledMultiColor({p.x+11,p.y+height-16},{p.x+11+bar*fill,p.y+height-12},top,top,accent,accent);
    }
    d->PopClipRect(); ImGui::Dummy({w,height});
}
}
