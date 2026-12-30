#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint64_t;
using Sums = std::array<Mask, 16>;
constexpr int prefix = 22;
constexpr int count = 47;
constexpr Mask all = (Mask(1) << count) - 1;
constexpr Mask first = (Mask(1) << prefix) - 1;
constexpr std::array<int, count> labels = {
    107,105,49,43,29,23,19,57,9,77,11,33,81,5,13,55,27,61,65,37,89,75,
    53,1,39,83,25,3,45,73,79,85,59,47,15,41,31,17,7,63,21,51,87,67,69,35,71
};
static_assert(8 * 107 < 64 * Sums().size());
std::vector<Mask> edges;
std::array<Mask, first + 1> blocked{};
std::uint64_t calls = 0;

Mask lowest(Mask x) {
    return x & -x;
}

// Copy s OR (s shifted by x) into next unless the two summands meet.
// All shifts here are positive odd integers below 128.
bool extend(const Sums& s, int x, Sums& next) {
    const int whole = x / 64, part = x % 64;
    next[0] = s[0];
    Mask carry = 0;
    for (int i = whole; i < int(s.size()); ++i) {
        Mask from = s[i-whole], more = (from << part) | carry;
        if (more & s[i]) return false;
        next[i] = s[i] | more;
        carry = from >> (64-part);
    }
    return true;
}

bool enumerate(int start, int size, Mask chosen, const Sums& sums) {
    if (size == 7) edges.push_back(chosen);
    for (int j = start; j < count; ++j) {
        Sums next;
        if (!extend(sums, labels[j], next)) continue;
        if (size == 7) return false;
        if (!enumerate(j+1, size+1, chosen | (Mask(1) << j), next)) return false;
    }
    return true;
}

void prepare() {
    // All single-label extensions of a prefix subset that complete an edge.
    for (Mask e : edges) {
        for (Mask t = e; t; t &= t-1) {
            Mask x = lowest(t);
            if ((e ^ x) <= first) blocked[e ^ x] |= x;
        }
    }
    for (Mask bit = 1; bit <= first; bit *= 2)
        for (Mask start = 0; start <= first; start += 2*bit)
            for (Mask i = start; i < start+bit; ++i)
                blocked[i+bit] |= blocked[i];
    // Vary the edge order to reach contradictions early.
    for (std::size_t n = edges.size(); n > 1; --n)
        std::swap(edges[n-1], edges[(n*n/3 + 97*n/11 + 127) % n]);
}

bool complete(Mask red, Mask blue, Mask hole) {
    ++calls;
    Mask banRed = 0, banBlue = 0;
    for (Mask e : edges) {
        Mask a = e & ~red, b = e & ~blue;
        if (!a || !b) return false;
        if (!(a & (a-1))) banRed |= a;
        if (!(b & (b-1))) banBlue |= b;
        if (banRed & banBlue & ~hole) return false;
    }
    Mask free = all & ~(red | blue | hole);
    if (!free) return true;
    if (free & (banRed | banBlue))
        return complete(red | (banBlue & free), blue | (banRed & free), hole);
    Mask x = lowest(free);
    return complete(red | x, blue, hole) || complete(red, blue | x, hole);
}

bool one_deletion() {
    for (int j = 0; j <= prefix; ++j) {
        // j=0 leaves the hole outside the prefix.
        Mask removed = j ? Mask(1) << (j-1) : 0;
        Mask domain = first ^ removed;
        for (Mask r = domain; ; r = (r-1) & domain) {
            Mask b = domain ^ r;
            if (r < b) break;  // Exchange the colors.
            Mask fr = blocked[r], fb = blocked[b];
            if ((r & fr) || (b & fb)) continue;
            Mask forced = fr & fb & (all ^ first);
            if (forced && (removed || (forced & (forced-1)))) continue;
            Mask holes = removed ? removed : (forced ? forced : all ^ first);
            for (Mask h = holes; h; h &= h-1) {
                Mask hole = lowest(h);
                Mask rest = all & ~(first | hole);
                if (complete(r | (fb & rest), b | (fr & rest), hole)) return true;
            }
        }
    }
    return false;
}

int main() {
    auto input = labels;
    std::sort(input.begin(),input.end());
    for (int i = 0; i < count; ++i)
        if (input[i] != (i < 45 ? 2*i+1 : 105+2*(i-45))) return 2;
    if (!enumerate(0,0,0,Sums{1}) || edges.empty()) return 3;
    prepare();
    Mask small = 0;
    for (int i = 0; i < count; ++i)
        if (labels[i] <= 45) small |= Mask(1) << i;
    if (!complete(small,all ^ small ^ 3,3)) return 4;
    calls = 0;
    if (one_deletion()) return 5;
    std::cout << edges.size() << " " << calls << "\n";
}
