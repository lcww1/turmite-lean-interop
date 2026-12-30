// Independent check for every row where the fast scan reports an interior gap.
// Rebuild the tight box and all four translated-cycler tests at every start.
// No residue reduction, candidate filtering, floor division or conflict list.
#include <algorithm>
#include <deque>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

struct Ant {
    // Abort on any out-of-range departure. All previous writes are inside.
    static constexpr int radius=2048;
    int x=0,y=0,h=0;
    vector<unsigned char> field=vector<unsigned char>(4*radius*radius);
    static bool stores(int a,int b){
        return -radius<=a && a<radius && -radius<=b && b<radius;
    }
    static int index(int a,int b){return (a+radius)*2*radius+(b+radius);}
    int read(int a,int b)const{return stores(a,b)?field[index(a,b)]:0;}
    void move(const string& word){
        if(!stores(x,y))throw runtime_error("expand board");
        auto& site=field[index(x,y)];
        h=(h+(word.at(site)=='L'?3:1))%4;
        site=(site+1)%word.size();
        switch(h){case 0:y++;break;case 1:x++;break;case 2:y--;break;case 3:x--;break;}
    }
};

bool rectangle(const Ant& a,const Ant& b,int dx,int dy,const deque<pair<int,int>>& departures){
    int l=a.x,r=a.x,s=a.y,n=a.y;
    for(auto [x,y]:departures){
        l=min(l,x); r=max(r,x); s=min(s,y); n=max(n,y);
    }
    for(int x=l;x<=r;x++)for(int y=s;y<=n;y++){
        int X=x+dx,Y=y+dy;
        if(l<=X&&X<=r&&s<=Y&&Y<=n){
            if(b.read(X,Y)!=a.read(x,y))return false;
        }else{
            if(a.read(x,y))return false;
            // Every forward ray first exits at a leading cell. Once outside
            // the storage frame it cannot return (the initial box is inside).
            for(;Ant::stores(X,Y);X+=dx,Y+=dy)if(a.read(X,Y))return false;
        }
    }
    return true;
}

int main(){
    string w;
    int T,p,dx,dy,last;
    while(cin>>w>>T>>p>>dx>>dy>>last){
        if(T<0||p<=0||p>100000||T>100000000||last<T||last>T+100000||
           w.size()>255||w.find_first_not_of("LR")!=string::npos||
           (!dx&&!dy)||abs(dx)>p||abs(dy)>p)return 2;
        Ant a;
        for(int i=0;i<T;i++)a.move(w);
        Ant b=a;
        deque<pair<int,int>> queue;
        for(int i=0;i<p;i++){queue.emplace_back(b.x,b.y);b.move(w);}
        cout<<w<<',';
        bool failing=false;
        int count=0;
        for(int t=T;t<=last+p;t++){
            if(a.h!=b.h||a.x+dx!=b.x||a.y+dy!=b.y||
               a.read(a.x,a.y)!=b.read(b.x,b.y))return 3;
            bool ok=rectangle(a,b,dx,dy,queue);
            if(!ok&&!failing){if(count++)cout<<' ';cout<<t<<'-';}
            if(ok&&failing)cout<<(t-1);
            failing=!ok;
            queue.pop_front();
            queue.emplace_back(b.x,b.y);
            a.move(w); b.move(w);
        }
        if(failing)return 4;
        cout<<endl;
    }
}
