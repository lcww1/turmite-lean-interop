// Independent finite cross-check. Use physical coordinates and two full
// boards. No residual phases, signed normalisation or proposed intervals.
// Input lines: word T p dx dy multiplier_bound last_offset_inclusive.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <iostream>
#include <unordered_map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Site = pair<int,int>;
struct Box {
    int l=1000000,r=-1000000,b=1000000,t=-1000000;
    void add(int x,int y) {
        l=min(x,l);r=max(x,r);b=min(y,b);t=max(y,t);
    }
    bool operator==(const Box &u) const {
        return l==u.l && r==u.r && b==u.b && t==u.t;
    }
    // Enumerate copies in order, stopping once a moving edge passes z.
    bool has(Site z,int x,int y) const {
        for (int a=z.first,c=z.second;;a-=x,c-=y) {
            if (a>=l && a<=r && c>=b && c<=t) return true;
            if ((x>=0 && a<l) || (x<=0 && a>r) ||
                (y>=0 && c<b) || (y<=0 && c>t)) return false;
        }
    }
};
struct Ant {
    static constexpr int R=2048;
    vector<unsigned char> board=vector<unsigned char>(4*R*R);
    int x=0,y=0,h=0;
    Box writes;
    static bool stores(int a,int b) {return a>=-R && a<R && b>=-R && b<R;}
    static int index(int a,int b){return (b+R)*2*R+a+R;}
    // The long, oblique period travels over 5,000 additional cells.
    unordered_map<uint64_t,unsigned char> far;
    static uint64_t key(int a,int b){
        return (uint64_t(uint32_t(a))<<32)|uint32_t(b);
    }
    int get(int a,int b) const {
        if(stores(a,b)) return board[index(a,b)];
        auto it=far.find(key(a,b));
        return it==far.end()?0:it->second;
    }
    void move(const string &w){
        writes.add(x,y);
        auto &c=stores(x,y)?board[index(x,y)]:far[key(x,y)];
        h=(h+(w.at(c)=='R'?1:3))%4;
        c=(c+1)%w.size();
        if(h%2==0) y+=1-h;
        else x+=2-h;
    }
};
struct Lag {
    int dx,dy,first=-1;
    vector<Site> clashes;
    vector<pair<int,int>> failed;
    bool hits(const Box& b) const {
        for(auto z:clashes) if(b.has(z,dx,dy)) return true;
        return false;
    }
};
// Minima of x, -x, y, -y over a sliding window of p physical moves.
vector<Box> boxes(Ant a,const string &w,int n,int p,int dx,int dy){
    vector<Box> out;
    deque<pair<int,int>> queues[4];
    vector<array<int,4>> history;
    for(int i=0;i<n+p;i++){
        array<int,4> s={a.x,a.y,a.h,a.get(a.x,a.y)};
        if(i>=p){
            auto old=history[i-p];
            old[0]+=dx; old[1]+=dy;
            if(s!=old) throw runtime_error("physical translation failed");
        }
        history.push_back(s);
        int vals[4]={a.x,-a.x,a.y,-a.y};
        for(int k=0;k<4;k++){
            auto &q=queues[k];
            if(!q.empty() && q.front().first<=i-p) q.pop_front();
            while(!q.empty() && q.back().second>=vals[k]) q.pop_back();
            q.emplace_back(i,vals[k]);
        }
        if(i>=p-1) out.push_back({queues[0].front().second,-queues[1].front().second,
                                   queues[2].front().second,-queues[3].front().second});
        a.move(w);
    }
    return out;
}
Box hull(Box a,Box b){
    a.add(b.l,b.b); a.add(b.r,b.t);
    return a;
}
int main(){
    ios::sync_with_stdio(false);
    string w;
    int t,p,dx,dy,bound,end;
    while(cin>>w>>t>>p>>dx>>dy>>bound>>end){
        if(t<0||t>100000000||p<1||p>40000||(!dx&&!dy)||abs(dx)>100||abs(dy)>100||
           bound<1||bound>1000||end<1||end>500000||w.size()>255||
           w.empty()||w.find_first_not_of("LR")!=string::npos) return 2;
        Ant a;
        for(int i=0;i<t;i++) a.move(w);
        auto h=boxes(a,w,end+p*bound,p,dx,dy);
        Ant b=a;
        vector<Lag> lags;
        for(int m=1;m<=bound;m++){
            for(int j=0;j<p;j++) b.move(w);
            int x=dx*m,y=dy*m;
            Lag g{x,y,-1,{},{}};
            int l=dx<0?min(a.writes.l,b.writes.l-x):h[0].l;
            int r=dx>0?max(a.writes.r,b.writes.r-x):h[0].r;
            int bottom=dy<0?min(a.writes.b,b.writes.b-y):h[0].b;
            int top=dy>0?max(a.writes.t,b.writes.t-y):h[0].t;
            for(int v=bottom;v<=top;v++) for(int u=l;u<=r;u++)
                if(a.get(u,v)!=b.get(u+x,v+y)) g.clashes.emplace_back(u,v);
            lags.push_back(std::move(g));
        }
        // A translated pair receives the same writes. Its inequality at
        // the first clock persists. Only membership in the sweep changes.
        cout<<"W "<<w<<'\n';
        for(int i=0;i<=end;){
            int j=i+1;
            while(j<=end && h[j]==h[i]) j++;
            vector<int> live,waiting;
            vector<Site> common;
            for(int m=1;m<=bound;m++){
                auto &g=lags[m-1];
                Box panel=hull(h[i],h[i+(m-1)*p]);
                if(!g.hits(panel)){
                    if(g.first<0) g.first=i;
                    continue;
                }
                if(j>end) throw runtime_error("test still fails at last checked offset");
                if(!g.failed.empty() && g.failed.back().second==i) g.failed.back().second=j;
                else g.failed.emplace_back(i,j);
                if(g.first<0) {waiting.push_back(m);continue;}
                if(live.empty()){
                    for(auto z:g.clashes) if(panel.has(z,g.dx,g.dy)) common.push_back(z);
                }else{
                    common.erase(remove_if(common.begin(),common.end(),[&](Site z){
                        return !panel.has(z,g.dx,g.dy) || !binary_search(
                            g.clashes.begin(),g.clashes.end(),z,[](Site a,Site b){
                                return pair(a.second,a.first)<pair(b.second,b.first);
                            });
                    }),common.end());
                }
                live.push_back(m);
            }
            if(live.size()>=2){
                cout<<"S "<<i<<' '<<j;
                for(int m:live) cout<<' '<<m;
                cout<<';';
                sort(common.begin(),common.end());
                for(auto z:common){
                    int reject=0;
                    for(int m:waiting){
                        const auto &g=lags[m-1];
                        if(!hull(h[i],h[i+(m-1)*p]).has(z,g.dx,g.dy)){reject=m;break;}
                        if(!binary_search(g.clashes.begin(),g.clashes.end(),z,[](Site a,Site b){
                            return pair(a.second,a.first)<pair(b.second,b.first);
                        })){reject=-m;break;}
                    }
                    cout<<' '<<z.first<<':'<<z.second<<':'<<reject;
                }
                cout<<'\n';
            }
            i=j;
        }
        for(int m=1;m<=bound;m++){
            cout<<"R "<<m;
            for(auto [a,b]:lags[m-1].failed) cout<<' '<<a<<'-'<<b;
            cout<<'\n';
        }
        cout<<"F";
        for(auto& g:lags) cout<<' '<<g.first;
        cout<<endl;
    }
}
