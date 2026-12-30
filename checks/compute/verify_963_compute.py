"""Finite witness, interval, rank and model arithmetic checks for Erdős #963.
The model calculations do not certify a universal bound.
"""
from fractions import Fraction as F
import hashlib
import json
from math import gcd
from pathlib import Path
import subprocess
import sys


def need(ok, what):
    if not ok:
        print("VIOLATION:", what)
        raise SystemExit(10)


def has_dissociated_k(elems, k):
    """Exact bitmask DFS: returns True iff elems (positive ints) has a dissociated k-subset."""
    arr = sorted(elems)
    n = len(arr)

    def dfs(start, chosen, mask):
        if chosen == k:
            return True
        if n - start < k - chosen:
            return False
        for i in range(start, n):
            x = arr[i]
            if (mask & (mask << x)) == 0:
                if dfs(i + 1, chosen + 1, mask | (mask << x)):
                    return True
        return False

    return dfs(0, 0, 1)


def verify_small_d_witnesses(strict_override_d4_size=None):
    """Verify exact d(P) for general g_max(1..5) and odd g_max^odd(1..6) witnesses."""
    general_cases = [
        (1, [1]),
        (2, [1, 2, 3]),
        (3, [1, 2, 3, 4, 5, 6]),
        (4, [x for x in range(1, 16) if x not in (11, 14)]),
        (5, list(range(1, 22)) + [24, 25, 27]),
    ]
    odd_cases = [
        (1, [1]),
        (2, [1, 3]),
        (3, [1, 3, 5, 7]),
        (4, [1, 3, 5, 7, 9, 11, 13]),
        (5, [x for x in range(1, 30, 2) if x != 25]),
        (6, list(range(1, 40, 2)) + [45, 49, 51, 55, 57]),
    ]
    out = {}
    for d, P in general_cases:
        need(len(P) == len(set(P)) and all(x > 0 for x in P), f"valid general set d={d}")
        need(has_dissociated_k(P, d), f"general witness d={d} must reach rank {d}")
        need(not has_dissociated_k(P, d + 1), f"general witness d={d} must avoid rank {d+1}")
        if d == 4 and strict_override_d4_size is not None:
            need(len(P) >= strict_override_d4_size, f"general d=4 size {len(P)} < {strict_override_d4_size}")
        need(len(P) < 2 ** d, f"general witness d={d} satisfies |P| < 2^d")
        out[f"gmax_d{d}"] = len(P)
    for d, P in odd_cases:
        need(len(P) == len(set(P)) and all(x > 0 and x % 2 == 1 for x in P), f"valid odd set d={d}")
        need(has_dissociated_k(P, d), f"odd witness d={d} must reach rank {d}")
        need(not has_dissociated_k(P, d + 1), f"odd witness d={d} must avoid rank {d+1}")
        need(len(P) <= 2 ** (d - 1), f"odd witness d={d} satisfies |P| <= 2^(d-1)")
        out[f"gmax_odd_d{d}"] = len(P)
    print(
        f"small_d_witnesses: g_max(1..5)>={[out[f'gmax_d{d}'] for d in range(1,6)]} "
        f"g_max_odd(1..6)>={[out[f'gmax_odd_d{d}'] for d in range(1,7)]}"
    )
    return out


def exact_bucket_joint_measure(x, y, M, rx, ry, p):
    """Exact rational (nonparallel_meas, parallel_meas, marg_x, marg_y) on t in [0, M).

    For each integer q_x in [0, M*x] with q_x == rx (mod M), the interval around q_x/x of
    half-width p/(2x) clipped to [0, M] contributes to event {||tx|| <= p/2, q_x == rx mod M}.
    Returns exact Fractions normalized by M.
    """
    half_p = p / 2
    ivx = []
    q = rx
    while q <= M * x:
        lo = max(F(0), F(q) - half_p) / x
        hi = min(F(M * x), F(q) + half_p) / x
        if hi > lo:
            ivx.append((lo, hi, q))
        q += M
    ivy = []
    q = ry
    while q <= M * y:
        lo = max(F(0), F(q) - half_p) / y
        hi = min(F(M * y), F(q) + half_p) / y
        if hi > lo:
            ivy.append((lo, hi, q))
        q += M
    marg_x = sum((hi - lo for lo, hi, _ in ivx), F(0)) / M
    marg_y = sum((hi - lo for lo, hi, _ in ivy), F(0)) / M
    nonpar = F(0)
    par = F(0)
    j = 0
    ny = len(ivy)
    for lx, hx, qx in ivx:
        while j < ny and ivy[j][1] <= lx:
            j += 1
        k = j
        while k < ny and ivy[k][0] < hx:
            lo = lx if lx > ivy[k][0] else ivy[k][0]
            hi = hx if hx < ivy[k][1] else ivy[k][1]
            if hi > lo:
                if qx * y == ivy[k][2] * x:
                    par += hi - lo
                else:
                    nonpar += hi - lo
            k += 1
    return nonpar / M, par / M, marg_x, marg_y


def verify_joint_measure_lemmas(nonpar_cap_factor=F(1)):
    """Exact rational verification of (M=1), (same-bucket), and cross-bucket failure."""
    cases_unb = 0
    max_ratio_unb = F(0)
    for p in (F(1, 5), F(1, 3), F(1, 2), F(1)):
        for x in range(1, 12):
            for y in range(x + 1, 13):
                nonpar, par, mx, my = exact_bucket_joint_measure(x, y, 1, 0, 0, p)
                need(mx == p and my == p, f"M=1 marginal mismatch ({x},{y},p={p})")
                exp_par = p * F(gcd(x, y), y)
                need(par == exp_par, f"M=1 parallel mismatch ({x},{y},p={p}): {par} != {exp_par}")
                ratio = nonpar / (p * p)
                need(ratio <= nonpar_cap_factor, f"M=1 nonpar ratio {ratio} > {nonpar_cap_factor}")
                if ratio > max_ratio_unb:
                    max_ratio_unb = ratio
                cases_unb += 1

    cases_same = 0
    max_ratio_same = F(0)
    for M in (2, 4, 8):
        for r in (0, M // 2):
            for p in (F(1, 4), F(1, 2), F(1)):
                for x in range(1, 14, 2):
                    for y in range(x + 2, 16, 2):
                        nonpar, par, mx, my = exact_bucket_joint_measure(x, y, M, r, r, p)
                        need(mx == p / M and my == p / M, f"same-bucket marginal M={M} r={r} ({x},{y})")
                        exp_par = (p / M) * F(gcd(x, y), y)
                        need(par == exp_par, f"same-bucket parallel M={M} r={r} ({x},{y})")
                        ratio = nonpar / ((p / M) ** 2)
                        need(ratio <= nonpar_cap_factor, f"same-bucket nonpar ratio {ratio} > {nonpar_cap_factor}")
                        if ratio > max_ratio_same:
                            max_ratio_same = ratio
                        cases_same += 1

    # Refute arbitrary cross-bucket product bound at M=2, (3, 27), r=(0, 1), p=1/4
    cb_nonpar, cb_par, cb_mx, cb_my = exact_bucket_joint_measure(3, 27, 2, 0, 1, F(1, 4))
    cb_ratio = cb_nonpar / ((F(1, 4) / 2) ** 2)
    need(cb_mx == F(1, 8) and cb_my == F(1, 8), "cross-bucket marginals")
    need(cb_par == 0 and cb_ratio == F(16, 9) and cb_ratio > 1, f"cross-bucket refutation {cb_ratio}")
    print(
        f"joint_measure: unbucketed={cases_unb} (max={max_ratio_unb}~{float(max_ratio_unb):.6f}) "
        f"same_bucket={cases_same} (max={max_ratio_same}~{float(max_ratio_same):.6f}) "
        f"cross_bucket_ratio={cb_ratio}~{float(cb_ratio):.6f}"
    )
    return {
        "joint_unb_cases": cases_unb,
        "joint_same_cases": cases_same,
        "joint_cross_bucket_ratio": str(cb_ratio),
    }


def v2_int(n):
    c = 0
    n = abs(n)
    while n > 0 and (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def min_2adic_dilate_cost_with_lifts(A, m, target_k):
    """Exact minimum sum of |r_i| over a in [1, m-1] for target_k distinct-v2 lifts r_i = a*y (mod m)."""
    best = None
    for a in range(1, m):
        buckets = {}
        for y in A:
            r0 = (a * y) % m
            if r0 > m - r0:
                r0 -= m
            # Check both nearest representative r0 and +/- m lifts within (-m, m)
            cands = [r0]
            if r0 > 0:
                cands.append(r0 - m)
            elif r0 < 0:
                cands.append(r0 + m)
            for r in cands:
                if r == 0:
                    continue
                v = v2_int(r)
                cost = abs(r)
                if v not in buckets or cost < buckets[v]:
                    buckets[v] = cost
        if len(buckets) >= target_k:
            vals = sorted(buckets.values())[:target_k]
            s = sum(vals)
            if best is None or s < best:
                best = s
    return best


def verify_refutations():
    """Exact integer/rational verification of max(P) and prime p=41 2-adic dilate refutations."""
    # 1. fixed max(P) pivot at d=3: P = {5,6,7,8,9,11,13,14}, pivot x = 14
    P14 = [5, 6, 7, 8, 9, 11, 13, 14]
    need(len(P14) == 8, "P14 size 8")
    A14 = [y for y in P14 if y != 14]
    # Direct nearest-center z_y (no lifts): check ALL a in [1, 13] fail to achieve sum < 14
    best_no_lift = None
    for a in range(1, 14):
        buckets = {}
        for y in A14:
            r0 = (a * y) % 14
            if r0 > 7:
                r0 -= 14
            if r0 == 0:
                continue
            v = v2_int(r0)
            c = abs(r0)
            if v not in buckets or c < buckets[v]:
                buckets[v] = c
        if len(buckets) >= 3:
            s = sum(sorted(buckets.values())[:3])
            if best_no_lift is None or s < best_no_lift:
                best_no_lift = s
    need(best_no_lift is None, f"max(P)=14 without lifts should have 0 3-bucket hits, got {best_no_lift}")
    best_with_lifts_14 = min_2adic_dilate_cost_with_lifts(A14, 14, 3)
    need(best_with_lifts_14 == 14, f"max(P)=14 with lifts min={best_with_lifts_14}, expected 14")

    # 2. Prime-modulus 2-adic dilate refutation at d=4, p=41: A = {1,3,4,5,9,12,14,15}
    p41 = 41
    A41 = [1, 3, 4, 5, 9, 12, 14, 15]
    need(len(A41) == 8 and all(1 <= y <= 20 for y in A41), "A41 valid d=4 CDC input")
    min_cost_41 = min_2adic_dilate_cost_with_lifts(A41, p41, 4)
    need(min_cost_41 == 45 and F(min_cost_41, p41) > 1, f"p=41 min_cost={min_cost_41}, expected 45")
    # Confirm A41 STILL satisfies Odd-Modulus CDC via {1, 3, 9, 14} mod 41
    W41 = [1, 3, 9, 14]
    need(all(w in A41 for w in W41), "W41 subset of A41")
    for e0 in (-1, 0, 1):
        for e1 in (-1, 0, 1):
            for e2 in (-1, 0, 1):
                for e3 in (-1, 0, 1):
                    if (e0, e1, e2, e3) == (0, 0, 0, 0):
                        continue
                    s = (e0 * W41[0] + e1 * W41[1] + e2 * W41[2] + e3 * W41[3]) % p41
                    need(s != 0, f"W41 mod 41 collision {(e0, e1, e2, e3)}")

    # 3. Hard determinant floor on consecOdd {1,3,...,2^d+1} for d=4..12
    for d in range(4, 13):
        M = 2 ** d
        xmax = M + 1
        floor_val = F(M // 2, xmax)
        # If q_x == 0 (mod M), q_y == M/2 (mod M), x, y odd <= M+1, then q_x*y - q_y*x == M/2 (mod M)
        # so |q_x*y - q_y*x| >= M/2, hence e_x*y + e_y*x >= M/2, so (e_x + e_y)*xmax >= M/2.
        need(floor_val > F(4, 9), f"consecOdd floor at d={d}: {floor_val}")

    # 4. Hall matching counterexample: P = {1,13,25,27,29,35,45}
    # All 21 5-subsets are dissociated (32 subset sums), all 7 6-subsets have 63 subset sums
    # -> zero 4-term relations -> both outside elements of any 5-basis share the single full 5-support!
    P_hall = [1, 13, 25, 27, 29, 35, 45]
    need(len(P_hall) == 7 and all(x > 0 and x % 2 == 1 for x in P_hall), "P_hall valid odd 7-set")
    from itertools import combinations
    for c5 in combinations(P_hall, 5):
        s = {0}
        for x in c5:
            s |= {v + x for v in s}
        need(len(s) == 32, f"P_hall 5-subset {c5} not dissociated: {len(s)}")
    for c6 in combinations(P_hall, 6):
        s = {0}
        for x in c6:
            s |= {v + x for v in s}
        need(len(s) == 63, f"P_hall 6-subset {c6} subset sums {len(s)} != 63")

    # 5. Coarse repeatable-pivot refutation at d=3, L=5 (proj mod 16): S={1,5,7}, D={1,5}
    # Dynamically verify every x in D16 has 2*x in signed_sums(S16 \ {x}) mod 16, yet lifted {1,15,5,7} IS dissociated mod 32!
    S16 = [1, 5, 7]
    D16 = [1, 5]
    for x in D16:
        rest = [y for y in S16 if y != x]
        hit = False
        for e0 in (-1, 0, 1):
            for e1 in (-1, 0, 1):
                if (e0 * rest[0] + e1 * rest[1] - 2 * x) % 16 == 0:
                    hit = True
        need(hit, f"coarse pivot x={x} should hit signed_sums({rest}) mod 16")
    lift_32 = [1, 15, 5, 7]
    sums_32 = {0}
    for x in lift_32:
        sums_32 |= {(v + x) % 32 for v in sums_32}
    need(len(sums_32) == 16, f"exact mod-32 lift {lift_32} should have 16 distinct sums, got {len(sums_32)}")

    print(
        f"refutations: maxPiv14_lifts={best_with_lifts_14}/14 "
        f"prime41_min_cost={min_cost_41}/{p41}~{float(F(min_cost_41, p41)):.6f} "
        f"(CDC witness {W41} OK) hall_counterex={P_hall} (21x32, 7x63 OK) "
        f"mod32_lift={lift_32} (16/16 sums OK)"
    )
    return {
        "prime41_min_cost_num": min_cost_41,
        "prime41_min_cost_den": p41,
        "hall_counterex_size": len(P_hall),
    }


def exact_rank_Q(rows):
    """Exact Gaussian elimination rank over Q (fractions.Fraction)."""
    mat = [[F(v) for v in row] for row in rows]
    nrows = len(mat)
    if nrows == 0:
        return 0
    ncols = len(mat[0])
    r = 0
    for col in range(ncols):
        if r >= nrows:
            break
        piv = -1
        for i in range(r, nrows):
            if mat[i][col] != 0:
                piv = i
                break
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pv = mat[r][col]
        for j in range(col, ncols):
            mat[r][j] /= pv
        for i in range(r + 1, nrows):
            fac = mat[i][col]
            if fac != 0:
                for j in range(col, ncols):
                    mat[i][j] -= fac * mat[r][j]
        r += 1
    return r


def antipodal_f_matrix(P, B, weights=None):
    """Build exact |P| x 2^{|B|-1} matrix of f_y^{(w)}(s) = w(s+y) - w(s-y) on antipodal pairs."""
    k = len(B)
    nsum = 1 << k
    M = nsum >> 1
    sums = [0] * nsum
    for mask in range(nsum):
        s = 0
        for i in range(k):
            if (mask >> i) & 1:
                s += B[i]
        sums[mask] = s
    need(len(set(sums)) == nsum, f"basis B={B} must be dissociated")
    sum_to_pair = {}
    for mask in range(nsum):
        pid = mask if mask < M else (mask ^ (nsum - 1))
        sum_to_pair[sums[mask]] = pid
    if weights is None:
        w = [1] * M
    else:
        w = list(weights)
    rows = []
    for y in P:
        row = [0] * M
        for j in range(M):
            s = sums[j]
            val = 0
            if (s + y) in sum_to_pair:
                val += w[sum_to_pair[s + y]]
            if (s - y) in sum_to_pair:
                val -= w[sum_to_pair[s - y]]
            row[j] = val
        rows.append(row)
    return rows


def verify_rank_f_and_weighted(require_unwt_p1_rank=20):
    """Exact Q-rank verification of rank_f breaks, weighted examples, and 4-cycle identity."""
    # 1. odd_d4_7 arbitrary-basis unweighted break B={1,5,9,11} (6/7), healed to 7/7 by weights
    P7 = [1, 3, 5, 7, 9, 11, 13]
    B7_bad = [1, 5, 9, 11]
    rk7_unwt = exact_rank_Q(antipodal_f_matrix(P7, B7_bad))
    need(rk7_unwt == 6, f"odd_d4_7 B={B7_bad} unweighted rank {rk7_unwt} != 6")
    # Exponential weights w(s) = 2^s + 2^{T-s} (T = 26)
    T7 = sum(B7_bad)
    sums7 = [sum(B7_bad[i] for i in range(4) if (m >> i) & 1) for m in range(8)]
    w7_exp = [(1 << s) + (1 << (T7 - s)) for s in sums7]
    rk7_exp = exact_rank_Q(antipodal_f_matrix(P7, B7_bad, w7_exp))
    need(rk7_exp == 7, f"odd_d4_7 B={B7_bad} exp-weighted rank {rk7_exp} != 7")

    # 2. P1_d6 maxSum basis break (20/21), healed to 21/21 by generic symmetric integer weights
    P1 = [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 29, 31, 33, 35, 39, 43, 47, 51, 53, 55, 57]
    B1_max = [23, 39, 47, 53, 55, 57]
    rk1_unwt = exact_rank_Q(antipodal_f_matrix(P1, B1_max))
    need(rk1_unwt == require_unwt_p1_rank, f"P1_d6 maxSum unweighted rank {rk1_unwt} != {require_unwt_p1_rank}")
    # Deterministic integer weights w_j = 1 + 7*j + 13*j^2 + 3*j^3 (exact over Q)
    w1_gen = [1 + 7 * j + 13 * j * j + 3 * j * j * j for j in range(32)]
    rk1_gen = exact_rank_Q(antipodal_f_matrix(P1, B1_max, w1_gen))
    need(rk1_gen == 21, f"P1_d6 maxSum weighted rank {rk1_gen} != 21")

    # 3. sym_8_d5 = {7,11,15,27,35,47,51,55}: exact all-24-bases audit (16/24 unwt pass, 24/24 weighted pass)
    Psym = [7, 11, 15, 27, 35, 47, 51, 55]
    need(not has_dissociated_k(Psym, 6), "symmetric set exceeds rank five")
    from itertools import combinations
    tot_sym = 0
    pass_sym_unwt = 0
    pass_sym_wt = 0
    w_sym = [1 + 5 * j + 11 * j * j for j in range(16)]
    for B in combinations(Psym, 5):
        s = {0}
        for x in B:
            s |= {v + x for v in s}
        if len(s) != 32:
            continue
        tot_sym += 1
        if exact_rank_Q(antipodal_f_matrix(Psym, list(B))) == 8:
            pass_sym_unwt += 1
        if exact_rank_Q(antipodal_f_matrix(Psym, list(B), w_sym)) == 8:
            pass_sym_wt += 1
    need(tot_sym == 24 and pass_sym_unwt == 16 and pass_sym_wt == 24,
         f"sym_8_d5 audit mismatch: tot={tot_sym} unwt={pass_sym_unwt} wt={pass_sym_wt}")

    # 4. Exact 4-cycle weighted cancellation identity (algebraic rank <= 3 for ALL symmetric weights w)
    # Rows on ([s0], [s1], [t0], [t1]) for 4-cycle y1=t0-s0, y2=t1-s0, y3=t0-s1, y4=t1-s1:
    for ws0, ws1, wt0, wt1 in [(3, 5, 7, 11), (13, 17, 19, 23), (2, 9, 25, 49)]:
        M4 = [
            [wt0, 0, -ws0, 0],
            [wt1, 0, 0, -ws0],
            [0, wt0, -ws1, 0],
            [0, wt1, 0, -ws1],
        ]
        # Exact null combination: wt1*ws1*r0 - wt0*ws1*r1 - wt1*ws0*r2 + wt0*ws0*r3 == 0
        coeffs = [wt1 * ws1, -wt0 * ws1, -wt1 * ws0, wt0 * ws0]
        for col in range(4):
            lin = sum(coeffs[r] * M4[r][col] for r in range(4))
            need(lin == 0, f"4-cycle identity failed at col={col}")
        need(exact_rank_Q(M4) == 3, "4-cycle exact rank must be 3")

    print(
        f"rank_f_and_weighted: odd_d4_7_Bbad={rk7_unwt}/7->exp={rk7_exp}/7 "
        f"P1_d6_maxSum={rk1_unwt}/21->wt={rk1_gen}/21 "
        f"sym_8_d5={pass_sym_unwt}/{tot_sym}->wt={pass_sym_wt}/{tot_sym} "
        f"4cycle_id=EXACT_RANK_3"
    )
    return {
        "rankf_odd_d4_bad_rk": rk7_unwt,
        "rankf_p1_d6_maxsum_rk": rk1_unwt,
        "rankf_sym8_unwt_pass": pass_sym_unwt,
        "rankf_sym8_total_bases": tot_sym,
        "rankf_sym8_wt_pass": pass_sym_wt,
    }


def exp_neg_lower_exact(u, n_odd=11):
    """Exact rational lower bound on exp(-u) for u >= 0 via alternating Taylor truncation.

    Wait: for large u, alternating Taylor can go negative, so clip at 0;
    for all u >= 0 and odd n_odd, sum_{k=0}^{n_odd} (-u)^k / k! <= exp(-u) identically
    (since remainder is +u^{n_odd+1}/(n_odd+1)! * exp(-xi) >= 0).
    For u > 2, use exp(-u) = (exp(-u/s))^s with s = ceil(u) so u/s <= 1!
    """
    if u == 0:
        return F(1)
    s = int(u) + 1
    v = u / s
    # Compute sum_{k=0}^{n_odd} (-v)^k / k! with 0 < v <= 1
    term = F(1)
    total = F(1)
    for k in range(1, n_odd + 1):
        term = -term * v / k
        total += term
    if total <= 0:
        return F(0)
    return total ** s


def poisson_cdf_lower_exact(lam, m):
    """Exact rational lower bound on P(Pois(lam) < m) = exp(-lam) * sum_{j=0}^{m-1} lam^j / j!."""
    poly = F(0)
    term = F(1)
    for j in range(m):
        if j > 0:
            term = term * lam / j
        poly += term
    return exp_neg_lower_exact(lam) * poly


def verify_cozuya_near_audit():
    """Exact rational audit of cozuya Near* at r=3, C=1, alpha=(1,1) (ideal Poisson lower bound).

    For r=3, C=1, alpha=(1,1): n/M = 4, D_last = 16, D_early_i = 16 * 2^{i+1} (i=0,1,2 -> 32,64,128).
    For each list with Poisson rate D*h^2 and target rank m (staggered g_max+1 indices 1,2,4 in last list,
    rank 1 in early lists), P(Pois(D*h^2) < m) is strictly decreasing in h >= 0, so a right-endpoint
    Riemann sum on [0, 1] with exact rational exp(-u) lower bounds is a rigorous rational lower bound
    on the ideal Poisson expected total price.
    """
    N_grid = 20
    # Terminal list (D_last = 16), staggered ranks m = 1, 2, 4
    lb_last = F(0)
    for m in (1, 2, 4):
        s = F(0)
        for k in range(1, N_grid + 1):
            h = F(k, N_grid)
            s += poisson_cdf_lower_exact(16 * h * h, m)
        lb_last += s / N_grid
    # Early lists (D = 32, 64, 128), rank m = 1
    lb_early = F(0)
    for D in (32, 64, 128):
        s = F(0)
        for k in range(1, N_grid + 1):
            h = F(k, N_grid)
            s += poisson_cdf_lower_exact(D * h * h, 1)
        lb_early += s / N_grid
    lb_total = lb_last + lb_early
    need(lb_total > F(6, 5), f"cozuya Near* C=1 alpha=1 ideal Poisson lower bound {float(lb_total):.6f} <= 6/5")
    print(
        f"cozuya_near_C1_lb: early>={float(lb_early):.6f} "
        f"last>={float(lb_last):.6f} total>={float(lb_total):.6f} > 1.200000"
    )
    return {
        "cozuya_c1_ideal_poisson_lb_float": f"{float(lb_total):.4f}",
        "cozuya_c1_ideal_poisson_exceeds": "6/5",
    }


def verify_rigidity_and_weighted_transfer():
    """Exact verification of F_2-rigidity cofactor bounds and transfer cutoff arithmetic."""
    # 1. Hadamard bound: max(P) <= (2*floor((d+1)/2) * sqrt(d-1))^{d-1}
    # Square both sides for exact integer comparison:
    # d=4: (4 * sqrt(3))^3 -> squared = 4^6 * 3^3 = 4096 * 27 = 110592; 332^2 = 110224 < 110592 < 333^2 = 110889 -> floor = 332!
    d4_sq = (4 ** 6) * (3 ** 3)
    need(332 ** 2 < d4_sq < 333 ** 2, f"d=4 Hadamard floor check {d4_sq}")
    # d=5: (6 * sqrt(4))^4 = 12^4 = 20736 (exact integer!)
    d5_val = (6 * 2) ** 4
    need(d5_val == 20736, f"d=5 Hadamard check {d5_val}")

    # 2. Independent verification of transfer weighted-transfer constants (d0 = 2^60 + 8)
    K = 61
    t = 2 * K + 6
    D = 130 * (K + 1) * (t + 1)
    need(D == 1039740, "transfer D")
    need(D ** 3 + t <= 2 ** (K - 1), "transfer cube budget")
    need(F(63, 62) ** 6 < 2, "transfer induction ratio")
    factor = F(22, 7) ** 2 / 8 * (2 + F(99, 70) + F(1, 8)) ** 2
    need(factor == F(118831801, 7683200) and factor < 16, f"transfer factor {factor}")
    b = F(32, 130)
    need(b == F(16, 65), "transfer b=16/65")
    final_ratio = 2 * b + (2 - b) / (2 ** 8)
    need(final_ratio == F(4153, 8320) and final_ratio < F(1, 2), f"transfer final {final_ratio}")
    d0 = 2 ** 60 + 8
    print(
        f"rigidity_and_transfer: d4_hadamard<=332 d5_hadamard<=20736 "
        f"transfer_factor={factor}~{float(factor):.6f} transfer_final={final_ratio}~{float(final_ratio):.6f} d0={d0}"
    )
    return {
        "rigidity_d4_max": 332,
        "rigidity_d5_max": d5_val,
        "transfer_d0": d0,
        "transfer_final_ratio": str(final_ratio),
    }


def run_self_test():
    for flag, expected_rc, expected_token in [
        ("--plant-small-d", 10, "VIOLATION:"),
        ("--plant-joint", 10, "VIOLATION:"),
        ("--plant-rankf", 10, "VIOLATION:"),
        ("--control", 0, "CONTROL_OK"),
    ]:
        res = subprocess.run([sys.executable, __file__, flag], text=True, capture_output=True)
        need(
            res.returncode == expected_rc and expected_token in res.stdout,
            f"self-test {flag} rc={res.returncode} stdout={res.stdout!r}",
        )
        print(f"self_test {flag}: rc={res.returncode} -> {res.stdout.strip()}")


def main():
    if "--self-test" in sys.argv:
        run_self_test()
        return
    if "--plant-small-d" in sys.argv:
        # Planted violation: tighten general d=4 witness requirement from 13 to 14
        verify_small_d_witnesses(strict_override_d4_size=14)
        print("UNEXPECTED_PASS")
        return
    if "--plant-joint" in sys.argv:
        # Planted violation: tighten non-parallel ratio cap from 1 to 1/2
        verify_joint_measure_lemmas(nonpar_cap_factor=F(1, 2))
        print("UNEXPECTED_PASS")
        return
    if "--plant-rankf" in sys.argv:
        # Planted violation: demand full unweighted rank 21 on P1_d6 maxSum basis (actual is 20)
        verify_rank_f_and_weighted(require_unwt_p1_rank=21)
        print("UNEXPECTED_PASS")
        return
    if "--control" in sys.argv:
        verify_small_d_witnesses(strict_override_d4_size=13)
        verify_joint_measure_lemmas(nonpar_cap_factor=F(1))
        verify_rank_f_and_weighted(require_unwt_p1_rank=20)
        print("CONTROL_OK")
        return

    constants = {}
    constants.update(verify_small_d_witnesses())
    constants.update(verify_joint_measure_lemmas())
    constants.update(verify_refutations())
    constants.update(verify_rank_f_and_weighted())
    constants.update(verify_cozuya_near_audit())
    constants.update(verify_rigidity_and_weighted_transfer())

    path = Path(__file__)
    manifest = {
        "script": path.name,
        "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "constants": {k: str(v) for k, v in constants.items()},
    }
    path.with_name("constants.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
