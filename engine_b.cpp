// Engine B for Erdos #963: Completely independent explicit-sum-list + byte-array DFS (ZERO bitsets, ZERO external bounds!).
// Parallelized across the top element (2 threads) in ASCENDING index order for the remaining elements.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <thread>
#include <vector>

using u64 = uint64_t;

struct ExplicitChecker {
    std::vector<int> A;
    int N, K, need_sum;
    std::vector<int> suf_max[10]; // suf_max[r][i] = sum of largest r elements in A[i..N-1]

    struct Worker {
        const ExplicitChecker* E;
        uint8_t seen[1024];
        int sums[256];
        u64 nodes = 0;
        int wit[10];

        // Ascending DFS over indices [lo .. hi_lim] choosing `rem` elements
        bool dfs_asc(int lo, int hi_lim, int rem, int cur_sum, int sz) {
            nodes++;
            if (rem == 0) return true;
            if (hi_lim - lo + 1 < rem) return false;
            // Max possible sum from choosing `rem` largest elements in [lo..hi_lim]:
            int top_sum = 0;
            for (int t = 0; t < rem; ++t) top_sum += E->A[hi_lim - t];
            if (cur_sum + top_sum < E->need_sum) return false;

            for (int i = lo; i <= hi_lim - rem + 1; ++i) {
                int x = E->A[i];
                // Check if any sums[j] + x is already in seen[]
                bool ok = true;
                for (int j = 0; j < sz; ++j) {
                    if (seen[sums[j] + x]) { ok = false; break; }
                }
                if (!ok) continue;
                for (int j = 0; j < sz; ++j) {
                    int ns = sums[j] + x;
                    sums[sz + j] = ns;
                    seen[ns] = 1;
                }
                wit[E->K - rem] = x;
                if (dfs_asc(i + 1, hi_lim, rem - 1, cur_sum + x, sz * 2)) return true;
                for (int j = 0; j < sz; ++j) seen[sums[sz + j]] = 0;
            }
            return false;
        }
    };

    bool has_dissociated(std::vector<int> S, int k, u64& total_nodes, std::vector<int>& out_wit) {
        std::sort(S.begin(), S.end());
        A = S; N = (int)A.size(); K = k; need_sum = (1 << k) - 1;
        std::atomic<int> next_top{N - 1};
        std::atomic<bool> found{false};
        std::atomic<u64> tot_n{0};
        std::vector<int> w_res;

        auto run_th = [&]() {
            Worker W;
            W.E = this;
            std::memset(W.seen, 0, sizeof(W.seen));
            while (!found.load(std::memory_order_relaxed)) {
                int top = next_top.fetch_sub(1);
                if (top < K - 1) break;
                // Quick sum check with top fixed
                int max_s = 0;
                for (int t = 0; t < K; ++t) max_s += A[top - t];
                if (max_s < need_sum) continue;
                W.seen[0] = 1;
                W.seen[A[top]] = 1;
                W.sums[0] = 0;
                W.sums[1] = A[top];
                W.wit[0] = A[top];
                if (W.dfs_asc(0, top - 1, K - 1, A[top], 2)) {
                    if (!found.exchange(true)) {
                        w_res.assign(W.wit, W.wit + K);
                    }
                    break;
                }
                W.seen[0] = 0;
                W.seen[A[top]] = 0;
            }
            tot_n.fetch_add(W.nodes);
        };
        std::thread t1(run_th), t2(run_th);
        t1.join(); t2.join();
        total_nodes = tot_n.load();
        out_wit = w_res;
        return found.load();
    }
};

int main() {
    ExplicitChecker ec;
    auto run = [&](const char* name, std::vector<int> S, int k) {
        auto t0 = std::chrono::steady_clock::now();
        u64 nodes = 0;
        std::vector<int> wit;
        bool h = ec.has_dissociated(S, k, nodes, wit);
        auto t1 = std::chrono::steady_clock::now();
        std::printf("B %-18s |S|=%2zu k=%d has_k=%d nodes=%llu t=%.3fs",
                    name, S.size(), k, h, (unsigned long long)nodes,
                    std::chrono::duration<double>(t1 - t0).count());
        if (h) {
            std::sort(wit.begin(), wit.end());
            std::printf(" wit=[");
            for (size_t i = 0; i < wit.size(); ++i) std::printf("%d%s", wit[i], i + 1 < wit.size() ? "," : "]");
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
