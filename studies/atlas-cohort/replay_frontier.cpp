// Numerical cross-check only. The two Lean theorems retain their Entry premises.
// Read one word and clock. Emit the pose, the inclusive write bounds, and the
// bytes of the smallest rectangle covering all writes, ordered south to north.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

int main() {
    std::string word;
    std::uint64_t clock;
    if (!(std::cin >> word >> clock) || word.empty() || word.size() > 255 ||
        word.find_first_not_of("LR") != std::string::npos) return 1;
    constexpr int radius = 4096;
    constexpr int side = 2 * radius;
    std::vector<unsigned char> tape(side * side, 0);
    auto at = [](int x, int y) { return x + radius + side * (y + radius); };
    constexpr int dx[] = {0, 1, 0, -1};
    constexpr int dy[] = {1, 0, -1, 0};
    int x = 0, y = 0, face = 0;
    int west = 0, east = 0, south = 0, north = 0;
    for (std::uint64_t i = 0; i < clock; ++i) {
        if (x < -radius || x >= radius || y < -radius || y >= radius) {
            std::cerr << "Board exhausted at move " << i << '\n';
            return 2;
        }
        west = std::min(west, x);
        east = std::max(east, x);
        south = std::min(south, y);
        north = std::max(north, y);
        auto &phase = tape[at(x, y)];
        face = (face + (word[phase] == 'L' ? 3 : 1)) & 3;
        if (++phase == word.size()) phase = 0;
        x += dx[face];
        y += dy[face];
    }
    std::cout << x << ' ' << y << ' ' << face << ' ' << west << ' ' << east
              << ' ' << south << ' ' << north << '\n';
    for (int j = south; j <= north; ++j)
        std::cout.write(reinterpret_cast<const char*>(&tape[at(west, j)]), east - west + 1);
    return std::cout ? 0 : 3;
}
