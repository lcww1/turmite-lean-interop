// Numerical audit for the interrupted schedules in gap-blank.csv.
// Compare literal fields and all copies of the tight departure hull.
// The input is prepared by verify_opposite.py from the pinned roster.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using I = std::int64_t;
using Digit = unsigned char;
struct Reading { I x, y, h, phase; };
struct Problem { I m, first, lo, stop; };
struct Conflict { I x, y, left, right; };

// As in gap_blank.cpp, values at zero outside the written tiles are implicit.
struct Tape {
    using Tile = std::array<Digit,128*128>;
    std::map<std::pair<I,I>, Tile> tiles;
    Digit *last = nullptr;
    I west = 0, south = 0;
    Digit &at(I x, I y) {
        if (!last || std::uint64_t(x-west) >= 128 || std::uint64_t(y-south) >= 128) {
            west = x - ((x%128+128)%128);
            south = y - ((y%128+128)%128);
            last = tiles[{west,south}].data();
        }
        return last[(y-south)*128+x-west];
    }
    template<class F> void nonzero(F visit) const {
        for (const auto &[pos,tile] : tiles)
            for (I i=0; i<128*128; ++i)
                if (tile[i]) visit(pos.first+i%128, pos.second+i/128, tile[i]);
    }
};

struct Walk {
    const std::string &word;
    Tape tape;
    I x=0, y=0, head=0;
    explicit Walk(const std::string &w) : word(w) {}
    // A fork owns its own tile cache.
    Walk(const Walk &a) : word(a.word), x(a.x), y(a.y), head(a.head) {
        tape.tiles = a.tape.tiles;
    }
    Reading step() {
        auto &c=tape.at(x,y);
        Reading old{x,y,head,c};
        head = (head+(word[c]=='L' ? 3 : 1))&3;
        c = std::size_t(c+1)==word.size() ? 0 : c+1;
        x += (head==1)-(head==3);
        y += (head==0)-(head==2);
        return old;
    }
};

// Coordinates are signed along the drift *after* computing the physical walk.
struct Box {
    I west, east, south, north;
    bool operator==(const Box &b) const {
        return west==b.west && east==b.east && south==b.south && north==b.north;
    }
};
struct Window {
    std::array<std::deque<std::pair<I,I>>,4> queues;
    Box add(I i, I lag, I x, I y) {
        std::array<I,4> keys{-x,x,-y,y}, tops;
        for (int k=0; k<4; ++k) {
            auto &q=queues[k];
            while (!q.empty() && q.front().first<=i-lag) q.pop_front();
            while (!q.empty() && q.back().second<=keys[k]) q.pop_back();
            q.emplace_back(i,keys[k]);
            tops[k]=q.front().second;
        }
        return {-tops[0],tops[1],-tops[2],tops[3]};
    }
};

struct Stats {
    I count=0, pairs=0, copies=0, last=0;
    I corner=0, xSide=0, ySide=0, middle=0, incoming=0, both=0;
    I xTip=0, yTip=0;
};

// Test the single-site normal form against every occurrence. A site is
// identified within a fixed spelling and multiplier, in physical space.
// Every disagreement after the first pass is in a scheduled gap.
struct Run {
    I start=0, end=0, depth=0, count=0;
    void visit(I at, I j, I first, I q) {
        if (!count) {
            if (!(first<at && at<first+q)) throw std::runtime_error("late first hit");
            start=at; depth=j; end=at;
        }
        if (j==depth) {
            if (at!=end || at>=first+q) throw std::runtime_error("split interval");
            ++end;
        } else {
            const I length=end-start;
            if (j!=depth-count/length || at!=start+q*(depth-j)+count%length)
                throw std::runtime_error("shifted interval");
        }
        ++count;
    }
};

void report(std::ostream &out,const std::string &word,I m,I first,I sx,I sy,
            const std::vector<Conflict> &bad,const std::vector<Run> &runs) {
    bool found=false;
    for (std::size_t i=0;i<runs.size();++i) {
        const auto &a=runs[i];
        if (!a.count) continue;
        if (a.count!=(a.depth+1)*(a.end-a.start)) throw std::runtime_error("incomplete return");
        const auto &c=bad[i];
        found=true;
        out<<word<<','<<m<<','<<first<<','<<c.x*sx<<','<<c.y*sy<<','<<c.left<<','<<c.right
           <<','<<a.start-first<<','<<a.end-first<<','<<a.depth<<'\n';
    }
    if (!found) throw std::runtime_error("missing run");
}

// Count each physical disagreement once. The interval of copy indices
// gives a separate count with multiplicity. Check both possible tips.
Stats measure(Box b, const std::vector<Conflict> &bad, I dx, I dy, I low, I high, I m,
              std::vector<std::pair<I,I>> &active) {
    active.clear();
    Stats s;
    for (const auto &pair : bad) {
        const I x=pair.x, y=pair.y, l=pair.left, r=pair.right;
        if (x<b.west || y<b.south) continue;
        I j=std::max({I(0),(x-b.east+dx-1)/dx,(y-b.north+dy-1)/dy});
        I k=std::min((x-b.west)/dx,(y-b.south)/dy);
        if (k<j) continue;
        if (k!=j) throw std::runtime_error("multiple copies");
        active.emplace_back(&pair-bad.data(),j);
        ++s.pairs;
        s.copies+=k-j+1;
        s.last=std::max(s.last,k);
        if (!l) ++s.incoming;
        if (l && r) ++s.both;
        I cross=x*(dy/m)-y*(dx/m);
        if (cross>high) ++s.xSide;
        else if (cross<low) ++s.ySide;
        else ++s.middle;
        auto tip=[&](I a, I c) {
            return (x-a)%dx==0 && (y-c)%dy==0 && (x-a)/dx==(y-c)/dy;
        };
        if (tip(b.east,b.south)) ++s.xTip;
        if (tip(b.west,b.north)) ++s.yTip;
    }
    return s;
}

void scan(const std::string &word, I T, I p, I dx, I dy, const std::vector<Problem> &gaps,
          std::ostream &out) {
    if (word.empty() || word.size()>16 || word.find_first_not_of("LR")!=std::string::npos ||
        !dx || !dy || T<0 || p<1) throw std::runtime_error("unexpected rule or drift");
    const I sx=dx<0?-1:1, sy=dy<0?-1:1, u=sx*dx, v=sy*dy;
    I n=0;
    for (auto g : gaps) {
        if (g.lo<=0 || g.stop<=g.lo || g.m<=0) throw std::runtime_error("invalid gap");
        n=std::max(n,g.m*p+g.stop+1);
    }
    Walk first(word);
    for (I i=0;i<T;++i) first.step();
    Walk literal(first), after(first);
    std::vector<Reading> path;
    I low=std::numeric_limits<I>::max(), high=std::numeric_limits<I>::min();
    for (I i=0;i<n;++i) {
        auto a=literal.step();
        path.push_back(a);
        I cross=a.x*sx*v-a.y*sy*u;
        if (i<p) {
            low=std::min(low,cross);
            high=std::max(high,cross);
        } else {
            auto b=path[i-p];
            if (a.h!=b.h || a.phase!=b.phase || a.x!=b.x+dx || a.y!=b.y+dy)
                throw std::runtime_error(word+" reading law breaks inside sample");
        }
    }
    I advanced=0;
    std::vector<Conflict> bad;
    std::vector<Run> runs;
    I pass=0;
    for (const auto &gap : gaps) {
        const I m=gap.m, lo=gap.lo, stop=gap.stop;
        const I q=p*m;
        if (advanced>q) throw std::runtime_error("unordered multiplier");
        if (advanced<q) {
            if (advanced) report(out,word,advanced/p,pass,sx,sy,bad,runs);
            pass=gap.first;
            while (advanced<q) {after.step();++advanced;}
            bad.clear();
            // Compare at T. The checked reading law guarantees equal updates
            // at the two corresponding sites through T+stop, so no unequal
            // ordered pair appears, disappears or changes digits.
            first.tape.nonzero([&](I x,I y,I l) {
                I r=after.tape.at(x+dx*m,y+dy*m);
                if (l!=r) bad.push_back({x*sx,y*sy,l,r});
            });
            after.tape.nonzero([&](I x,I y,I r) {
                x-=dx*m; y-=dy*m;
                if (!first.tape.at(x,y)) bad.push_back({x*sx,y*sy,0,r});
            });
            runs.assign(bad.size(),Run{});
        }
        if (gap.first!=pass) throw std::runtime_error("inconsistent first pass");
        std::vector<std::pair<I,I>> active;
        Window window;
        Box previous{};
        Stats last{}, total{};
        for (I i=lo-1;i<stop+q;++i) {
            const auto &r=path[i];
            Box box=window.add(i,q,r.x*sx,r.y*sy);
            I at=i-q+1;
            if (at<lo-1) continue;
            if (at==lo-1 || !(box==previous)) last=measure(box,bad,u*m,v*m,low,high,m,active);
            previous=box;
            if (bool(last.pairs)!=(lo<=at && at<stop))
                throw std::runtime_error(word+" wrong gap boundary or intervening pass");
            if (!last.pairs) continue;
            for (const auto &entry : active) runs[entry.first].visit(at,entry.second,pass,q);
            total.pairs+=last.pairs;
            total.copies+=last.copies;
            total.last=std::max(total.last,last.last);
            total.xSide+=last.xSide>0; total.ySide+=last.ySide>0;
            total.middle+=last.middle>0; total.incoming+=last.incoming>0;
            total.both+=last.both>0; total.xTip+=last.xTip>0; total.yTip+=last.yTip>0;
            total.corner+=last.xTip+last.yTip>0;
            total.count+=last.pairs==1;
        }
        auto tip=[](I x,I y){return std::string(y>0?"N":"S")+(x>0?"E":"W");};
        std::cout<<word<<','<<m<<','<<lo<<','<<stop<<','<<tip(sx,-sy)<<','<<tip(-sx,sy)
            <<','<<total.xSide<<','<<total.ySide<<','<<total.middle<<','<<total.xTip<<','<<total.yTip
            <<','<<total.corner<<','<<total.count<<','<<total.incoming<<','<<total.both
            <<','<<total.pairs<<','<<total.copies<<','<<total.last<<'\n';
    }
    report(out,word,advanced/p,pass,sx,sy,bad,runs);
    std::cout.flush();
}
} // namespace

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    std::ofstream out(argv[1]);
    out.exceptions(std::ofstream::failbit | std::ofstream::badbit);
    out<<"rule,m,first,x,y,left,right,lo,stop,depth\n";
    std::string word;
    I T,p,dx,dy,n;
    std::cout<<"rule,m,lo,stop,x_corner,y_corner,x_side,y_side,inside_strip,x_tip,y_tip,either_tip,single,incoming,both_nonzero,pairs,with_copies,max_copy\n";
    while (std::cin>>word>>T>>p>>dx>>dy>>n) {
        if (n<=0) return 2;
        std::vector<Problem> gaps(n);
        for (auto &g : gaps) if (!(std::cin>>g.m>>g.first>>g.lo>>g.stop)) return 3;
        scan(word,T,p,dx,dy,gaps,out);
    }
}
