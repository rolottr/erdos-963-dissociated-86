#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint64_t;
constexpr int bound = 41;
constexpr int need = 8;
constexpr int maxTail = 5*bound-20;

struct Sums {
    std::array<Mask, (6*maxTail)/64+1> w{1};
    int total = 0;
};

bool extend(const Sums& s, int x, Sums& out) {
    const int k=x/64, p=x%64;
    out = s;
    out.total += x;
    for (int j=0; j<=s.total/64; ++j) {
        Mask low = s.w[j] << p, high = s.w[j] >> (64-p);
        if (s.w[k+j] & low) return false;
        out.w[k+j] |= low;
        if (high) {
            if (s.w[k+j+1] & high) return false;
            out.w[k+j+1] |= high;
        }
    }
    return true;
}

std::vector<int> chosen, tail;
std::vector<Mask> after;
int bases=0;

bool hasSix(int start, int remaining, const Sums& s) {
    if (!remaining) return true;
    for (int i=start; i+remaining<=int(chosen.size()); ++i) {
        Sums next;
        if (extend(s,chosen[i],next) && hasSix(i+1,remaining-1,next)) return true;
    }
    return false;
}

bool search(Mask available) {
    if (chosen.size() == 5+need) return true;
    while (int(chosen.size()) + __builtin_popcountll(available) >= 5+need) {
        int i = __builtin_ctzll(available);
        available &= available-1;
        if (chosen.size() >= 7) {
            Sums start;
            extend(Sums{},tail[i],start);
            if (hasSix(0,5,start)) continue;
        }
        chosen.push_back(tail[i]);
        if (search(available & after[i])) return true;
        chosen.pop_back();
    }
    return false;
}

bool check(const Sums& s) {
    ++bases;
    tail.clear();
    for (int x=chosen.back()+2; x<=s.total; x+=2) {
        Sums next;
        if (!extend(s,x,next)) tail.push_back(x);
    }
    if (tail.size() < need) return false;
    if (tail.size() >= 64) return true;
    after.assign(tail.size(),0);
    std::array<Sums,5> four;
    for (int j=0; j<5; ++j)
        for (int i=0; i<5; ++i) if (i!=j) {
            Sums next;
            if (!extend(four[j],chosen[i],next)) return true;
            four[j]=next;
        }
    for (int i=0; i<int(tail.size()); ++i)
        for (int j=i+1; j<int(tail.size()); ++j) {
            bool possible=true;
            for (const Sums& q : four) {
                Sums u,v;
                if (extend(q,tail[i],u) && extend(u,tail[j],v)) {
                    possible=false;
                    break;
                }
            }
            if (possible) after[i] |= Mask(1)<<j;
        }
    return search((Mask(1)<<tail.size())-1);
}

bool generate(int start, const Sums& s) {
    if (chosen.size()==5) return check(s);
    for (int x=start; x<=bound; x+=2) {
        Sums next;
        if (!extend(s,x,next)) continue;
        chosen.push_back(x);
        if (generate(x+2,next)) return true;
        chosen.pop_back();
    }
    return false;
}

int main() {
    if (generate(1,Sums{})) return 1;
    std::cout << bases << "\n";
}
