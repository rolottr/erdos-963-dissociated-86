// Engine A for Erdos #963: Raw exhaustive descending bitset DFS (ZERO external bounds/MIN_MAX!).
// Only uses the elementary pigeonhole bound: a k-element dissociated set of positive integers has
// 2^k - 1 distinct positive subset sums, so its total sum must be >= 2^k - 1.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>

using u64 = uint64_t;

struct BSet {
    u64 w[16];
    int nw;
    void init(int max_s) {
        nw = (max_s >> 6) + 1;
        for (int i = 0; i < nw; ++i) w[i] = 0;
        w[0] = 1ULL;
    }
    inline bool try_add(int shift, BSet& dst) const {
        int ws = shift >> 6, bs = shift & 63;
        dst.nw = nw;
        if (bs == 0) {
            for (int i = 0; i < nw; ++i) {
                u64 sh = (i >= ws) ? w[i - ws] : 0ULL;
                if (w[i] & sh) return false;
                dst.w[i] = w[i] | sh;
            }
        } else {
            int rbs = 64 - bs;
            for (int i = 0; i < nw; ++i) {
                u64 sh = ((i >= ws) ? (w[i - ws] << bs) : 0ULL) | ((i > ws) ? (w[i - ws - 1] >> rbs) : 0ULL);
                if (w[i] & sh) return false;
                dst.w[i] = w[i] | sh;
            }
        }
        return true;
    }
};

struct RawChecker {
    std::vector<int> A, pref;
    int K, need_sum;
    u64 nodes = 0;
    int witness[10];

    bool dfs(int hi, int rem, int cur_sum, const BSet& bs) {
        nodes++;
        if (rem == 0) return true;
        if (hi + 1 < rem) return false;
        if (cur_sum + (pref[hi + 1] - pref[hi + 1 - rem]) < need_sum) return false;
        BSet nxt;
        for (int i = hi; i >= rem - 1; --i) {
            if (cur_sum + (pref[i + 1] - pref[i + 1 - rem]) < need_sum) break;
            if (bs.try_add(A[i], nxt)) {
                witness[K - rem] = A[i];
                if (dfs(i - 1, rem - 1, cur_sum + A[i], nxt)) return true;
            }
        }
        return false;
    }

    bool has_dissociated(std::vector<int> S, int k) {
        std::sort(S.begin(), S.end());
        A = S; K = k; need_sum = (1 << k) - 1; nodes = 0;
        int n = (int)A.size();
        pref.assign(n + 1, 0);
        for (int i = 0; i < n; ++i) pref[i + 1] = pref[i] + A[i];
        BSet bs; bs.init(pref[n] - pref[n - k]);
        return dfs(n - 1, k, 0, bs);
    }
};

int main() {
    RawChecker rc;
    auto run = [&](const char* name, std::vector<int> S, int k) {
        auto t0 = std::chrono::steady_clock::now();
        bool h = rc.has_dissociated(S, k);
        auto t1 = std::chrono::steady_clock::now();
        std::printf("A %-18s |S|=%2zu k=%d has_k=%d nodes=%llu t=%.3fs",
                    name, S.size(), k, h, (unsigned long long)rc.nodes,
                    std::chrono::duration<double>(t1 - t0).count());
        if (h) {
            std::printf(" wit=[");
            for (int i = 0; i < k; ++i) std::printf("%d%s", rc.witness[i], i + 1 < k ? "," : "]");
        }
        std::printf("\n");
    };

    std::vector<int> s86;
    for (int i = 1; i <= 83; ++i) if (i != 80) s86.push_back(i);
    for (int x : {86, 87, 88, 91}) s86.push_back(x);

    std::vector<int> s86_plus80 = s86; s86_plus80.push_back(80);
    std::vector<int> s86_plus84 = s86; s86_plus84.push_back(84);
    std::vector<int> int83, int84;
    for (int i = 1; i <= 83; ++i) int83.push_back(i);
    for (int i = 1; i <= 84; ++i) int84.push_back(i);
    std::vector<int> b85;
    for (int i = 1; i <= 77; ++i) b85.push_back(i);
    for (int x : {79, 80, 81, 82, 83, 91, 93, 101}) b85.push_back(x);

    run("S86_new_record", s86, 8);
    run("S86_plus_80_neg", s86_plus80, 8);
    run("S86_plus_84_neg", s86_plus84, 8);
    run("backlands85", b85, 8);
    run("interval_1_83", int83, 8);
    run("interval_1_84_neg", int84, 8);
    return 0;
}
