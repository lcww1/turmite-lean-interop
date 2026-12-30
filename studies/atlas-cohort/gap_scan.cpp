// clang++ -O3 -std=c++17 gap_scan.cpp -o gap_scan
// Standard input has one whitespace-separated rule T p dx dy per line.
// Numerical diagnostic only. Assumes the proposed observation law after T.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using I = int64_t;
struct Point { I x,y; };
struct Box {
    I a,b,c,e;
    void add(Point z) {
        a=min(a,z.x); b=max(b,z.x); c=min(c,z.y); e=max(e,z.y);
    }
    bool same(Box h) const { return a==h.a && b==h.b && c==h.c && e==h.e; }
};
// Only allocated tiles are scanned. Negative coordinates use floor division.
struct Board {
    using Tile=array<unsigned char,128*128>;
    map<pair<I,I>,Tile> tiles;
    Tile *last=nullptr;
    I a=0,b=0;
    static I base(I x){return x-((x%128+128)%128);}
    unsigned char &at(I x,I y){
        if(!last || uint64_t(x-a)>=128 || uint64_t(y-b)>=128){
            a=base(x);b=base(y);last=&tiles[{a,b}];
        }
        return (*last)[(y-b)*128+x-a];
    }
    template<class F> void support(F f) const {
        for(auto &[k,t]:tiles) for(int i=0;i<128*128;i++) if(t[i])
            f(k.first+i%128,k.second+i/128);
    }
};
int main(int argc, char **argv){
    // Also usable as a diagnostic on its own. At the proposed onset,
    // distinguish losing the predecessor from adding a new extreme point.
    bool wrap = argc==2 && string(argv[1])=="--wrap";
    if(argc!=1 && !wrap) return 2;
    string w;
    I T,p,dx,dy;
    while(cin>>w>>T>>p>>dx>>dy){
        if(w.empty()||w.size()>255||w.find_first_not_of("LR")!=string::npos||
            T<0||p<=0||(!dx&&!dy)) return 2;
        Board end,start;
        int h=0,h0=0;
        I x=0,y=0;
        // Reflect each decreasing axis to simplify the interval arithmetic.
        I sx=dx<0?-1:1,sy=dy<0?-1:1,u=dx*sx,v=dy*sy;
        Point predecessor{};
        vector<Point> path; path.reserve(p);
        for(I t=0;t<T+p;t++){
            if(t==T-1) predecessor={x*sx,y*sy};
            if(t==T){if(!wrap) start.tiles=end.tiles;h0=h;}
            if(t>=T) path.push_back({x*sx,y*sy});
            auto &z=end.at(x,y);
            h=(h+(w[z]=='R'?1:3))&3;
            z=(z+1==w.size()?0:z+1);
            x+=(h==1)-(h==3); y+=(h==0)-(h==2);
        }
        if(h!=h0||x*sx!=path[0].x+u||y*sy!=path[0].y+v) return 3;
        Box full{path[0].x,path[0].x,path[0].y,path[0].y};
        for(auto z:path) full.add(z);
        if(wrap){
            if(!T || path.back().x!=predecessor.x+u || path.back().y!=predecessor.y+v) return 4;
            Box before{predecessor.x,predecessor.x,predecessor.y,predecessor.y};
            for(I i=0;i<p-1;i++) before.add(path[i]);
            auto outside=[](Box b,Point z){
                return z.x<b.a || z.x>b.b || z.y<b.c || z.y>b.e;
            };
            cout<<w<<','<<outside(full,predecessor)<<','<<outside(before,path.back())
                <<','<<!before.same(full)<<'\n';
            continue;
        }
        set<pair<I,I>> conflict;
        auto test=[&](I a,I b){
            if(a*sx>=full.a && b*sy>=full.c && (u||a*sx<=full.b) && (v||b*sy<=full.e)
                && start.at(a,b)!=end.at(a+dx,b+dy)) conflict.emplace(a*sx,b*sy);
        };
        // Read a snapshot of the keys to avoid visiting newly allocated zero tiles.
        vector<Point> keys;
        start.support([&](I a,I b){keys.push_back({a,b});});
        end.support([&](I a,I b){keys.push_back({a-dx,b-dy});});
        for(auto z:keys)test(z.x,z.y);
        using Span=pair<I,I>;
        vector<Span> intervals;
        // Count good-to-bad transitions directly from successive heights.
        I gaps=0, initial=0, previous=0;
        if(!conflict.empty()){
            // At r the block contains suffix [r,p) and the shifted prefix [0,r).
            // Its minima are min(suffix minimum, shifted full minimum).
            // Its maxima are max(full maximum, shifted prefix maximum).
            vector<Point> low(p);
            Box suffix{full.b,full.b,full.e,full.e},high=full,prev=full;
            for(I i=p;i-->0;){
                suffix.add(path[i]);
                low[i]={min(suffix.a,full.a+u),min(suffix.c,full.c+v)};
            }
            I first=0;
            auto emit=[&](I stop){
                I last=-1;
                for(auto [a,b]:conflict){
                    if(a<prev.a||b<prev.c)continue;
                    I j=u?(a-prev.a)/u:(b-prev.c)/v;
                    if(v)j=min(j,(b-prev.c)/v);
                    if(a<=prev.b+j*u && b<=prev.e+j*v)last=max(last,j);
                }
                I height=last+1;
                if(first==0)initial=height;
                else gaps+=max<I>(0,height-previous);
                previous=height;
                for(I j=0;j<=last;j++)intervals.emplace_back(T+p*j+first,T+p*j+stop-1);
            };
            for(I i=0;i<p;i++){
                Box next{low[i].x,high.b,low[i].y,high.e};
                if(!prev.same(next)){emit(i);prev=next;first=i;}
                high.add({path[i].x+u,path[i].y+v});
            }
            emit(p);
            gaps+=max<I>(0,initial-1-previous);
        }
        sort(intervals.begin(),intervals.end());
        vector<Span> merged;
        for(auto s:intervals){
            if(!merged.empty()&&s.first<=merged.back().second+1)
                merged.back().second=max(s.second,merged.back().second);
            else merged.push_back(s);
        }
        if(gaps!=I(merged.size())-(!merged.empty()&&merged.front().first==T))return 4;
        cout<<w<<','<<T<<','<<p<<','<<dx<<','<<dy<<','<<conflict.size()<<','
            <<gaps<<',';
        for(auto [a,b]:merged)cout<<(a==merged.front().first?"":" ")<<a<<'-'<<b;
        cout<<endl;
    }
}
