// Stream one packed period from the pinned Atlas. Sort by drift class,
// then chronological order at a far translated site (descending offset).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Visit {
    int x, y, offset, i;
    bool operator<(const Visit& b) const {
        if (x != b.x) return x < b.x;
        if (y != b.y) return y < b.y;
        if (offset != b.offset) return offset > b.offset;
        return i < b.i;
    }
};
int main(int argc, char** argv) {
    if (argc != 8) return 2;
    const string w = argv[1];
    const int p = stoi(argv[2]), dx = stoi(argv[3]), dy = stoi(argv[4]);
    const int x0 = stoi(argv[5]), y0 = stoi(argv[6]), h0 = stoi(argv[7]);
    if (!dx || p <= 0 || h0 < 0 || h0 > 3) return 3;
    int x = x0, y = y0, h = h0;
    vector<unsigned char> reads(p), heading(p);
    if (!cin.read(reinterpret_cast<char*>(reads.data()), p)) return 4;
    vector<Visit> visits;
    visits.reserve(p);
    for (int i = 0; i < p; ++i) {
        if (reads[i] >= w.size()) return 5;
        heading[i] = h;
        int m = x/dx;
        if (x%dx && (x<0)!=(dx<0)) --m;
        visits.push_back({x-m*dx, y-m*dy, m, i});
        h = (h+(w[reads[i]]=='R' ? 1 : 3))%4;
        x += (h==1)-(h==3);
        y += (h==0)-(h==2);
    }
    if (x!=x0+dx || y!=y0+dy || h!=h0) return 6;
    for (int l=1; l<=p/2; ++l)
        if (p%l==0 && equal(heading.begin()+l,heading.end(),heading.begin())) return 7;
    sort(visits.begin(), visits.end());
    int lo=p, hi=0, witness=-1;
    for (int i=0, j; i<p; i=j) {
        for (j=i; j<p && visits[i].x==visits[j].x && visits[i].y==visits[j].y; ++j)
            if (reads[visits[j].i] != (j-i)%w.size()) return 8;
        if (j-i < lo) witness = visits[i].i;
        lo = min(lo,j-i);
        hi = max(hi,j-i);
    }
    cout << lo << ' ' << hi << ' ' << witness << '\n';
}
