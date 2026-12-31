// Exploratory full-history scan. All outputs, including those past the
// verified prefix, are numerical. Compile with c++ -O3 -std=c++17.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Point = std::pair<int,int>;
// A fresh mark has no previous departures. At loss we want departure
// counts before the losing move and the time of the most recent visit.
struct History { int visits=0, last=-1; };
using Counts = std::map<Point,History>;
struct Frontier {
    int sx,sy;
    std::vector<Point> active;
    std::string name() const {
        return std::string(sy>0?"N":"S")+(sx>0?"E":"W");
    }
    bool weak(Point p,Point q) const {
        return sx*p.first>=sx*q.first && sy*p.second>=sy*q.second;
    }
    void insert(int t,Point head,Point from,const Counts& counts) {
        for (auto z:active) if (weak(z,head)) return;
        auto last=std::remove_if(active.begin(),active.end(),[&](Point z) {
            if (!weak(head,z)) return false;
            auto [x,y]=z;
            const int dx=std::abs(head.first-x), dy=std::abs(head.second-y);
            const bool away=from!=z;
            const int count=counts.at(z).visits-int(!away);
            if (count>3 || count<0 || dx+dy==0 ||
                (away && (dx*dy!=0 || (dx==0)!=(t%2==1))))
                throw std::logic_error("Count, displacement or crossing parity");
            std::cout<<"loss,"<<t<<','<<name()<<','<<x<<','<<y<<','<<count<<','
                     <<from.first<<','<<from.second<<','<<head.first<<','<<head.second
                     <<','<<away<<','<<dx+dy<<','<<counts.at(z).last<<'\n';
            return true;
        });
        active.erase(last,active.end());
        active.push_back(head);
    }
};

int main() {
    const std::string word="LLLRLLRRLLLLRRR";
    const int dx[]={0,1,0,-1}, dy[]={1,0,-1,0};
    int x=0,y=0,h=0;
    Point prev{0,0};
    Counts counts;
    std::array<Frontier,4> fronts{{{1,1,{}},{-1,1,{}},{-1,-1,{}},{1,-1,{}}}};
    std::cout<<"event,time,order,x,y,count,from_x,from_y,to_x,to_y,away,distance,latest\n";
    for (int t=0;t<=62357192;t++) {
        const Point z{x,y};
        auto [it,fresh]=counts.try_emplace(z);
        // A repeated landing cannot alter a frontier of the reached set.
        if (fresh) for (auto& f:fronts) f.insert(t,z,prev,counts);
        if ((t>0 && t%8388608==0) || t==29136120 || t==61587456 || t==62357192) {
            for (const auto& f:fronts) for (auto a:f.active)
                std::cout<<"mark,"<<t<<','<<f.name()<<','<<a.first<<','<<a.second
                         <<','<<counts.at(a).visits<<",,,,,,,\n";
        }
        if (t==62357192) break;
        it->second.last=t;
        const int phase=it->second.visits++%int(word.size());
        h=(h+(word[phase]=='L'?3:1))%4;
        prev=z;
        x+=dx[h]; y+=dy[h];
    }
}
