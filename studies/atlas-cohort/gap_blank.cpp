// c++ -std=c++17 -O3 gap_blank.cpp -o gap_blank
// Input and clock conventions match gap_scan.cpp. Only numerical evidence.
// A fixed defect field suffices for all block lengths. See GAP-BLANK.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;
struct Cell { I x,y; };
struct Box {
    I l,b,r,t;
    void add(Cell z){
        l=min(l,z.x); b=min(b,z.y); r=max(r,z.x); t=max(t,z.y);
    }
    bool same(Box z) const {return l==z.l && b==z.b && r==z.r && t==z.t;}
};
struct Tape {
    using Tile=array<unsigned char,128*128>;
    map<pair<I,I>,Tile> tiles;
    unsigned char *last=nullptr;
    I l=0,b=0;
    unsigned char &at(I x,I y){
        if(!last || uint64_t(x-l)>=128 || uint64_t(y-b)>=128){
            l=x-((x%128+128)%128); b=y-((y%128+128)%128);
            last=tiles[{l,b}].data();
        }
        return last[(y-b)*128+x-l];
    }
};
struct Run {
    I first;
    Box box;
    // Last possible lower-edge contact K, earliest upper-edge contact J.
    vector<pair<I,I>> pairs;
    vector<bool> failed;
};
// --field adds the signed-coordinate bounds and all initial waits.
// For each nonzero residual phase, report the reflected cell and value.
// The original CSV stays byte-identical without the option.
int main(int argc, char **argv){
    bool field=argc==2 && string(argv[1])=="--field";
    if(argc!=1&&!field)return 5;
    string word;
    I T,p,dx,dy;
    while(cin>>word>>T>>p>>dx>>dy){
        if(word.empty()||word.size()>255||word.find_first_not_of("LR")!=string::npos||
           T<1||p<=0||(!dx&&!dy))return 2;
        I u=abs(dx),v=abs(dy);
        Tape tape;
        I x=0,y=0,h=0;
        auto move=[&](){
            auto &c=tape.at(x,y);
            h=(h+(word[c]=='L'?3:1))&3;
            c=(c+1==word.size()?0:c+1);
            x+=((h==1)-(h==3))*(dx<0?-1:1);
            y+=((h==0)-(h==2))*(dy<0?-1:1);
        };
        for(I i=0;i<T;i++)move();
        auto head=h;
        vector<Cell> path;
        for(I i=0;i<p;i++){path.push_back({x,y});move();}
        if(h!=head || x!=path[0].x+u || y!=path[0].y+v)return 3;
        Box full{path[0].x,path[0].y,path[0].x,path[0].y};
        for(auto z:path)full.add(z);
        // Undo the p writes. Also subtract one for every departure
        // strictly ahead on the same displacement orbit in this period.
        for(auto z:path){
            for(;z.x>=full.l && z.y>=full.b; z.x-=u,z.y-=v){
                auto &c=tape.at(z.x,z.y);
                c=(c==0?word.size()-1:c-1);
            }
        }
        vector<Cell> defects;
        for(auto &[offset,tile]:tape.tiles)for(int i=0;i<128*128;i++)if(tile[i]){
            I a=offset.first+i%128,b=offset.second+i/128;
            if(a>=full.l&&b>=full.b&&(u||a<=full.r)&&(v||b<=full.t))defects.push_back({a,b});
        }
        vector<Cell> low(p);
        Box suffix{full.r,full.t,full.r,full.t}, high=full;
        for(I i=p;i-->0;){
            suffix.add(path[i]);
            low[i]={min(suffix.l,full.l+u),min(suffix.b,full.b+v)};
        }
        vector<Run> runs;
        I limit=1,cycles=0;
        for(I i=0;i<p;i++){
            Box box{low[i].x,low[i].y,high.r,high.t};
            high.add({path[i].x+u,path[i].y+v});
            if(!runs.empty() && runs.back().box.same(box))continue;
            map<I,I> best;
            for(auto [a,b]:defects){
                if(a<box.l || b<box.b)continue;
                I k=u?(a-box.l)/u:(b-box.b)/v;
                if(v)k=min(k,(b-box.b)/v);
                I j=0;
                if(a>box.r)j=max(j,(a-box.r+u-1)/u);
                if(b>box.t)j=max(j,(b-box.t+v-1)/v);
                auto it=best.find(k);
                if(it==best.end() || j<it->second)best[k]=j;
            }
            Run r{i,box,{},{}};
            for(auto [k,j]:best){
                r.pairs.push_back({k,j});
                cycles=max(cycles,k+1);
                limit=max(limit,j+1);
            }
            runs.push_back(std::move(r));
        }
        for(auto &r:runs)r.failed.resize(cycles+1);
        // From m=limit on, every contact with the lower edges also
        // meets the enlarged upper edges already in the first copy.
        if(field){
            cout<<"W "<<word<<' '<<T<<' '<<p<<' '<<dx<<' '<<dy<<' '<<cycles<<' '<<limit<<'\n';
            for(auto z:defects)cout<<"D "<<z.x<<' '<<z.y<<' '<<int(tape.at(z.x,z.y))<<'\n';
            for(auto &r:runs)cout<<"B "<<r.first<<' '<<r.box.l<<' '<<r.box.b<<' '<<r.box.r<<' '<<r.box.t<<'\n';
        } else cout<<word<<','<<defects.size()<<','<<cycles<<','<<limit<<',';
        for(I m=1;m<=limit;m++){
            for(auto &r:runs){
                fill(r.failed.begin(),r.failed.end(),false);
                for(auto [k,j]:r.pairs){
                    for(I b=k;b>=max<I>(0,j-m+1);b--)r.failed[b]=true;
                }
                for(I k=cycles;k-->m;)if(r.failed[k])r.failed[k-m]=true;
            }
            bool last=true;
            I begin=0;
            vector<pair<I,I>> intervals;
            for(I k=0;k<=cycles;k++)for(auto &r:runs){
                I i=k*p+r.first;
                if(!r.failed[k] && last)intervals.emplace_back(begin,i);
                if(r.failed[k] && !last)begin=i;
                last=r.failed[k];
            }
            if(last || intervals.empty())return 4;
            if(field || m==1 || intervals.size()>1){
                if(m>1)cout<<' ';
                cout<<m;
                for(auto [a,b]:intervals)cout<<':'<<a<<'-'<<b;
            }
        }
        cout<<endl;
    }
}
