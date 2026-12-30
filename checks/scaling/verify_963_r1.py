#!/usr/bin/env python3
"""Deterministic Gate-0 verifier for Erdős #963 greedy and parity examples.

Independently re-verifies with exact integer/rational arithmetic:
  1. 9-point lemma sharpness: N(5,4) = 9 exact (greedy UB = 9, witness A8 = {1,2,3,4,5,6,8,9}
     has max_4free = 4), plus N(6,4) >= 13 witness {1..12} and greedy upper bounds N(r,4).
  2. Complement-closed antichain half-widths C(s-1, (s-3)/2) by exact MIS for s = 3, 5, and
     explicit odd-integer real-realizability witnesses for s = 3, 5, 7, 9.
  3. Exact scaling & crossover of the descending-greedy + v2-shell bounds F_odd(d) and
     M_v2(d) for d = 1..14, middle-layer widths of {-1,0,1}^r, and cofactor box bounds C(h).
  4. Audit counterexamples/edge-case witnesses for k=6 (-M + s(v) > 0) and the parity-saturation refinement ({10,13,16,17}, 2*(2,1,-1,-1) = (4,2,-2,-2)).
  5. Direct subset-sum verification of all discovered extremal witnesses (odd, positive,
     signed) and Conway-Guy dissociated witnesses up to k = 9.
"""
import argparse
import hashlib
import itertools
import json
import math
import os
import subprocess
import sys
from fractions import Fraction


VIOLATION_EXIT = 10


class VerificationViolation(Exception):
    """Raised when an exact mathematical check fails."""


def fail_violation(name, detail):
    print(f"VIOLATION: {name}: {detail}")
    raise VerificationViolation(f"{name}: {detail}")


def require(cond, name, detail):
    if not cond:
        fail_violation(name, detail)


def has_signed_4rel(S):
    """Exact check whether sorted positive sequence S has a signed 4-term relation."""
    for a, b, c, d in itertools.combinations(S, 4):
        if a + b + c == d or a + d == b + c:
            return True
    return False


def max_4free(A):
    """Exact maximum size of a subset of positive set A avoiding signed 4-term relations."""
    S = sorted(A)
    n = len(S)
    by_l = [[] for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                for l in range(k + 1, n):
                    if S[i] + S[j] + S[k] == S[l] or S[i] + S[l] == S[j] + S[k]:
                        by_l[l].append((i, j, k))
    best = [0]

    def dfs(idx, sz, mask):
        if sz + (n - idx) <= best[0]:
            return
        if sz > best[0]:
            best[0] = sz
        for i in range(idx, n):
            ok = True
            if sz >= 3 and by_l[i]:
                for a, b, c in by_l[i]:
                    if (mask & (1 << a)) and (mask & (1 << b)) and (mask & (1 << c)):
                        ok = False
                        break
            if ok:
                dfs(i + 1, sz + 1, mask | (1 << i))

    dfs(0, 0, 0)
    return best[0]


def is_dissociated(B):
    """Exact subset-sum dissociatedness check over Z (works for positive or signed integers)."""
    sums = {0}
    for x in B:
        if x == 0:
            return False
        nxt = {s + x for s in sums}
        if nxt & sums:
            return False
        sums |= nxt
    return True


def has_dissociated_k(A, k):
    """Exact check whether finite integer set A contains a dissociated subset of size k."""
    nz = [x for x in A if x != 0]
    n = len(nz)
    if n < k:
        return False
    all_pos = all(x > 0 for x in nz)
    if all_pos:
        nz.sort(reverse=True)
        pref = [0] * (n + 1)
        for i, v in enumerate(nz):
            pref[i + 1] = pref[i] + v
        min_sum = (1 << k) - 1

        def dfs_pos(start, depth, cur_sum, mask):
            if depth == k:
                return True
            need = k - depth
            if start + need > n:
                return False
            if cur_sum + (pref[start + need] - pref[start]) < min_sum:
                return False
            for i in range(start, n - need + 1):
                x = nz[i]
                if cur_sum + x + (pref[i + need] - pref[i + 1]) < min_sum:
                    break
                shifted = mask << x
                if mask & shifted:
                    continue
                if dfs_pos(i + 1, depth + 1, cur_sum + x, mask | shifted):
                    return True
            return False

        return dfs_pos(0, 0, 0, 1)
    else:
        # Exact bitmask over shifted integer sums (offset = sum of |negatives|)
        nz.sort(key=lambda v: (-abs(v), v))
        offset = sum(-x for x in nz if x < 0)

        def dfs_signed(start, depth, mask):
            if depth == k:
                return True
            need = k - depth
            for i in range(start, n - need + 1):
                x = nz[i]
                shifted = (mask << x) if x > 0 else (mask >> (-x))
                if mask & shifted:
                    continue
                if dfs_signed(i + 1, depth + 1, mask | shifted):
                    return True
            return False

        return dfs_signed(0, 0, 1 << offset)


def exact_max_dissociated(A):
    """Exact maximum dissociated subset size d(A)."""
    best = 0
    for k in range(1, len(A) + 1):
        if has_dissociated_k(A, k):
            best = k
        else:
            break
    return best


def verify_nine_point_sharpness(A8=None, ub_r5=9):
    """Verify N(5,4) = 9 exact sharpness and greedy upper bounds."""
    if A8 is None:
        A8 = [1, 2, 3, 4, 5, 6, 8, 9]
    require(len(A8) == 8 and len(set(A8)) == 8 and all(x > 0 for x in A8),
            "nine_point_witness_shape", f"expected 8 distinct positive ints, got {A8}")
    m4 = max_4free(A8)
    require(m4 == 4, "nine_point_sharpness", f"expected max_4free(A8)==4, got {m4}")
    greedy_ub5 = 4 + math.comb(4, 3) + 1
    require(greedy_ub5 == ub_r5, "nine_point_greedy_ub",
            f"expected greedy UB {ub_r5}, got {greedy_ub5}")
    # Also verify N(6,4) >= 13 witness {1..12}
    A12 = list(range(1, 13))
    m4_12 = max_4free(A12)
    require(m4_12 == 5, "n64_lower_witness", f"expected max_4free([1..12])==5, got {m4_12}")
    return {
        "n54_exact": greedy_ub5,
        "a8_max_4free": m4,
        "a12_max_4free": m4_12,
        "n64_greedy_ub": 5 + math.comb(5, 3) + 1,
        "n74_greedy_ub": 6 + math.comb(6, 3) + 1,
        "n84_greedy_ub": 7 + math.comb(7, 3) + 1,
    }


def exact_half_antichain_mis(s):
    """Exact max size of intersecting antichain in 2^[s] with set sizes <= (s-1)//2."""
    half = (s - 1) // 2
    cands = []
    for mask in range(1, 1 << s):
        if bin(mask).count("1") <= half:
            cands.append(mask)
    n = len(cands)
    adj = [0] * n
    for i in range(n):
        a = cands[i]
        for j in range(i + 1, n):
            b = cands[j]
            inter = a & b
            if inter != 0 and inter != a and inter != b:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    best = [0]

    def dfs(avail, sz):
        if sz + bin(avail).count("1") <= best[0]:
            return
        if sz > best[0]:
            best[0] = sz
        m = avail
        while m:
            lsb = m & -m
            idx = lsb.bit_length() - 1
            m ^= lsb
            dfs(m & adj[idx], sz + 1)

    dfs((1 << n) - 1, 0)
    return best[0]


def verify_antichains_and_realizability(expected_half=None):
    """Verify complement-closed antichain widths and odd-integer real-realizability."""
    if expected_half is None:
        expected_half = {3: 1, 5: 4, 7: 15, 9: 56}
    for s in (3, 5):
        got = exact_half_antichain_mis(s)
        formula = math.comb(s - 1, (s - 3) // 2)
        require(got == formula == expected_half[s], f"antichain_mis_s{s}",
                f"s={s}: MIS={got}, formula={formula}, expected={expected_half[s]}")
    # Real-realizability witness for s = 3, 5, 7, 9: b1 = 25001, b_i = 10001 + 2*(s-i)
    for s in (3, 5, 7, 9):
        b = [25001] + [10001 + 2 * (s - i) for i in range(2, s + 1)]
        require(all(b[i] > b[i + 1] > 0 for i in range(s - 1)), f"realize_monotone_s{s}",
                f"basis not strictly descending: {b}")
        feasible = []
        for mask in range(1 << s):
            val = sum(b[i] if ((mask >> i) & 1) else -b[i] for i in range(s))
            if 0 < val < b[-1]:
                feasible.append(mask)
        formula = math.comb(s - 1, (s - 3) // 2)
        require(len(feasible) == formula == expected_half[s], f"realize_count_s{s}",
                f"s={s}: feasible={len(feasible)}, expected={expected_half[s]}")
        # Verify F_S U (-F_S) is an antichain in {0,1}^s
        full_mask = (1 << s) - 1
        sym = set(feasible) | {full_mask ^ m for m in feasible}
        require(len(sym) == 2 * len(feasible), f"realize_disjoint_s{s}", "complement collision")
        for u in sym:
            for v in sym:
                if u != v and (u & v) == u:
                    fail_violation(f"realize_antichain_s{s}", f"comparable masks {u} < {v}")
    return {
        "antichain_half_s3": expected_half[3],
        "antichain_half_s5": expected_half[5],
        "antichain_half_s7": expected_half[7],
        "antichain_half_s9": expected_half[9],
    }


def F_odd_greedy(d):
    return d + sum(math.comb(d, s) * math.comb(s - 1, (s - 3) // 2) for s in range(3, d + 1, 2))


def trinomial_mid(r):
    dp = {0: 1}
    for _ in range(r):
        ndp = {}
        for k, v in dp.items():
            for delta in (-1, 0, 1):
                ndp[k + delta] = ndp.get(k + delta, 0) + v
        dp = ndp
    return dp[0]


def verify_scaling_and_crossovers(pos_cap_d7=255, parts_ii_cap_d4=15):
    """Verify exact scaling of F_odd(d), M_v2(d), crossovers, and cofactor bounds."""
    f_vals = {}
    m_vals = {}
    cum = 0
    for d in range(1, 15):
        f = F_odd_greedy(d)
        cum += f
        f_vals[d] = f
        m_vals[d] = cum
    # Check exact closures & crossovers
    require(m_vals[4] <= parts_ii_cap_d4 and m_vals[4] < (1 << 4), "parts_ii_d4_closure",
            f"M_v2(4)={m_vals[4]} exceeds cap {parts_ii_cap_d4}")
    require(m_vals[5] >= (1 << 5) and f_vals[5] > (1 << 4), "parts_ii_d5_crossover",
            f"expected parts.ii crossover at d=5, got F_odd(5)={f_vals[5]}, M_v2(5)={m_vals[5]}")
    require(m_vals[7] <= pos_cap_d7 and m_vals[7] < (1 << 8), "positive_d7_closure",
            f"M_v2(7)={m_vals[7]} exceeds cap {pos_cap_d7}")
    require(m_vals[8] >= (1 << 9), "positive_d8_crossover",
            f"expected positive crossover at d=8, got M_v2(8)={m_vals[8]}")
    # Exact cofactor bound at h=5: (5-1)^(4/2) * 6!/2 = 16 * 360 = 5760
    cof_h5 = (4 ** 2) * (math.factorial(6) // 2)
    require(cof_h5 == 5760, "cofactor_h5", f"expected 5760, got {cof_h5}")
    # Exact cofactor bound at h=7: (7-1)^(6/2) * 8!/2 = 216 * 20160 = 4354560
    cof_h7 = (6 ** 3) * (math.factorial(8) // 2)
    require(cof_h7 == 4354560, "cofactor_h7", f"expected 4354560, got {cof_h7}")
    # Ratio check for asymptotic 3^d/sqrt(d): F_odd(14)/F_odd(13) > 2.93
    ratio_14 = Fraction(f_vals[14], f_vals[13])
    require(ratio_14 > Fraction(293, 100), "asymptotic_ratio_14",
            f"expected ratio > 2.93, got {float(ratio_14):.6f}")
    # Middle-layer widths of {-1,0,1}^r
    mid3 = trinomial_mid(3)
    mid8 = trinomial_mid(8)
    require(mid3 == 7 and mid8 == 1107, "trinomial_mid", f"got mid3={mid3}, mid8={mid8}")
    return {
        "f_odd_d4": f_vals[4],
        "f_odd_d5": f_vals[5],
        "f_odd_d6": f_vals[6],
        "f_odd_d7": f_vals[7],
        "f_odd_d8": f_vals[8],
        "m_v2_d4": m_vals[4],
        "m_v2_d5": m_vals[5],
        "m_v2_d6": m_vals[6],
        "m_v2_d7": m_vals[7],
        "m_v2_d8": m_vals[8],
        "f_odd_d12": f_vals[12],
        "m_v2_d12": m_vals[12],
        "cofactor_h5": cof_h5,
        "cofactor_h7": cof_h7,
        "ratio_f14_f13": f"{float(ratio_14):.4f}",
    }


def verify_audit_edge_cases():
    """Verify two parity edge cases."""
    # 1. k=6 phrasing edge case: M=11, b2=9, b3=7 => -M + b2 + b3 = 5 in (0, M]
    M, b2, b3 = 11, 9, 7
    val = -M + b2 + b3
    require(0 < val <= M and is_dissociated([b3, b2, M]), "k6_neg_M_edge_case",
            f"expected 0 < {val} <= {M} with dissociated basis")
    # 2. Odd-sum short relation on dissociated positive set {10,13,16,17} + Z-saturation caveat
    B4 = [10, 13, 16, 17]
    require(is_dissociated(B4), "odd_sum_basis_diss", f"{B4} must be dissociated")
    r_odd = [2, 1, -1, -1]
    dot_odd = sum(c * b for c, b in zip(r_odd, B4))
    require(dot_odd == 0 and (sum(r_odd) % 2) == 1 and max(abs(c) for c in r_odd) == 2,
            "odd_sum_relation", f"expected height-2 odd-sum relation, dot={dot_odd}")
    r_even = [2 * c for c in r_odd]
    dot_even = sum(c * b for c, b in zip(r_even, B4))
    g = math.gcd(*r_even)
    sat = [c // g for c in r_even]
    require(dot_even == 0 and (sum(r_even) % 2) == 0 and (sum(sat) % 2) == 1,
            "z_saturation_caveat", f"doubled row {r_even} failed saturation parity check")
    return True


def verify_extremal_witnesses(P13_override=None):
    """Direct exact subset-sum verification of all discovered extremal & Conway-Guy witnesses."""
    odd_d3 = [1, 3, 5, 7]
    odd_d4 = [1, 5, 9, 13, 17, 23, 31]
    odd_d5 = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29]
    pos_d3 = [1, 2, 3, 4, 5, 6]
    pos_d4 = list(P13_override) if P13_override is not None else [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]
    pos_d5 = list(range(1, 22)) + [24, 25, 27]
    signed_d3 = list(range(-6, 7))
    signed_d4 = sorted([-x for x in pos_d4] + [0] + pos_d4)

    cases = [
        ("odd_d3", odd_d3, 3, 4),
        ("odd_d4", odd_d4, 4, 7),
        ("odd_d5", odd_d5, 5, 14),
        ("pos_d3", pos_d3, 3, 6),
        ("pos_d4", pos_d4, 4, 13),
        ("pos_d5", pos_d5, 5, 24),
        ("signed_d3", signed_d3, 3, 13),
        ("signed_d4", signed_d4, 4, 27),
    ]
    for label, S, target_d, expected_len in cases:
        require(len(S) == expected_len and len(set(S)) == expected_len, f"{label}_len",
                f"expected size {expected_len}, got {len(S)}")
        if label.startswith("odd_"):
            require(all(x > 0 and x % 2 == 1 for x in S), f"{label}_odd", "not all positive odd")
        elif label.startswith("pos_"):
            require(all(x > 0 for x in S), f"{label}_pos", "not all positive")
        require(has_dissociated_k(S, target_d), f"{label}_has_d",
                f"{label} missing dissociated {target_d}-subset")
        require(not has_dissociated_k(S, target_d + 1), f"{label}_no_d_plus_1",
                f"{label} unexpectedly has dissociated {target_d + 1}-subset")

    # Conway-Guy dissociated witnesses up to k = 9
    cg_cases = [
        ("cg4", [3, 5, 6, 7], 4),
        ("cg5", [6, 9, 11, 12, 13], 5),
        ("cg6", [11, 17, 20, 22, 23, 24], 6),
        ("cg8", [40, 60, 71, 77, 80, 82, 83, 84], 8),
        ("cg9", [77, 117, 137, 148, 154, 157, 159, 160, 161], 9),
    ]
    for label, B, k in cg_cases:
        require(len(B) == k and is_dissociated(B), f"{label}_diss", f"{label} not dissociated")

    return {
        "ext_odd_d3": len(odd_d3),
        "ext_odd_d4": len(odd_d4),
        "ext_odd_d5": len(odd_d5),
        "ext_pos_d3": len(pos_d3),
        "ext_pos_d4": len(pos_d4),
        "ext_pos_d5": len(pos_d5),
        "ext_signed_d3": len(signed_d3),
        "ext_signed_d4": len(signed_d4),
    }


def run_all_checks():
    c1 = verify_nine_point_sharpness()
    c2 = verify_antichains_and_realizability()
    c3 = verify_scaling_and_crossovers()
    verify_audit_edge_cases()
    c5 = verify_extremal_witnesses()
    consts = {}
    for d in (c1, c2, c3, c5):
        for k, v in d.items():
            consts[k] = str(v)
    return consts


def run_planted_case(case_name):
    """Execute one planted violation directly through the real verifier functions."""
    try:
        if case_name == "nine_point_mutated_a8":
            # Replace 9 by 7 -> {1,2,3,4,5,6,7,8} has max_4free = 5 != 4
            verify_nine_point_sharpness(A8=[1, 2, 3, 4, 5, 6, 7, 8])
        elif case_name == "positive_d7_tightened_cap":
            # Tighten M_v2(7) <= 224 downward (true value is 225)
            verify_scaling_and_crossovers(pos_cap_d7=224)
        elif case_name == "pos_d4_injected_11":
            # Replace 15 with 11 in P13 -> {1..10,11,12,13} contains {6,9,11,12,13} (d=5 > 4)
            verify_extremal_witnesses(P13_override=[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])
        else:
            print(f"unknown planted case: {case_name}", file=sys.stderr)
            return 2
    except VerificationViolation:
        return VIOLATION_EXIT
    print(f"UNEXPECTED_PASS: planted case {case_name} did not violate", file=sys.stderr)
    return 1


def run_self_test():
    """Direction-aware self-test: verifies 3 planted mutations exit 10 + VIOLATION, then passes control."""
    planted_cases = [
        "nine_point_mutated_a8",
        "positive_d7_tightened_cap",
        "pos_d4_injected_11",
    ]
    for case in planted_cases:
        proc = subprocess.run(
            [sys.executable, os.path.abspath(__file__), "--planted", case],
            capture_output=True,
            text=True,
            timeout=10,
        )
        if proc.returncode != VIOLATION_EXIT or "VIOLATION:" not in proc.stdout:
            print(
                f"SELF_TEST_ERROR: planted case {case} rc={proc.returncode} stdout={proc.stdout!r}",
                file=sys.stderr,
            )
            return 1
        print(f"PLANTED_OK ({case}): rc={proc.returncode} {proc.stdout.strip()}")
    # Positive control: invoke the real verification functions directly
    try:
        run_all_checks()
    except VerificationViolation as exc:
        print(f"SELF_TEST_CONTROL_ERROR: {exc}", file=sys.stderr)
        return 1
    print("CONTROL_OK")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true", help="run planted-violation + positive-control self-test")
    ap.add_argument("--planted", help="internal: run a single named planted violation (exits 10)")
    ap.add_argument("--write-constants", help="write constants.json bound to this script SHA-256")
    args = ap.parse_args(argv)

    if args.planted:
        return run_planted_case(args.planted)
    if args.self_test:
        return run_self_test()

    try:
        consts = run_all_checks()
    except VerificationViolation:
        return VIOLATION_EXIT

    # Print human-readable summary with exact integers and float margins
    print("=== Erdős #963 greedy scaling ===")
    print(f"1. 9-point lemma: N(5,4) = {consts['n54_exact']} exact (A8 max_4free = {consts['a8_max_4free']}, A12 max_4free = {consts['a12_max_4free']})")
    print(f"2. Complement-closed antichain half-widths (s=3,5,7,9): {consts['antichain_half_s3']}, {consts['antichain_half_s5']}, {consts['antichain_half_s7']}, {consts['antichain_half_s9']} (all odd-real-realizable)")
    print(f"3. Greedy scaling: F_odd(4..8) = {consts['f_odd_d4']}, {consts['f_odd_d5']}, {consts['f_odd_d6']}, {consts['f_odd_d7']}, {consts['f_odd_d8']}")
    print(f"   v2-shell sum:   M_v2(4..8)  = {consts['m_v2_d4']} ({int(consts['m_v2_d4'])/16:.3f}*2^4), "
          f"{consts['m_v2_d5']} ({int(consts['m_v2_d5'])/32:.3f}*2^5), "
          f"{consts['m_v2_d6']} ({int(consts['m_v2_d6'])/128:.3f}*2^7), "
          f"{consts['m_v2_d7']} ({int(consts['m_v2_d7'])/256:.3f}*2^8), "
          f"{consts['m_v2_d8']} ({int(consts['m_v2_d8'])/512:.3f}*2^9)")
    print(f"   d=12: F_odd(12)={consts['f_odd_d12']}, M_v2(12)={consts['m_v2_d12']} ({int(consts['m_v2_d12'])/4096:.3f}*2^12), F_odd(14)/F_odd(13)={consts['ratio_f14_f13']}")
    print(f"   Cofactor boxes: h=5 -> {consts['cofactor_h5']}, h=7 -> {consts['cofactor_h7']}")
    print("4. Audit edge cases: k=6 (-M+s(v)>0) and odd-sum/Z-saturation ({10,13,16,17}) verified")
    print(f"5. Witnesses verified: odd(3..5)=({consts['ext_odd_d3']},{consts['ext_odd_d4']},{consts['ext_odd_d5']}), "
          f"pos(3..5)=({consts['ext_pos_d3']},{consts['ext_pos_d4']},{consts['ext_pos_d5']}), "
          f"signed(3..4)=({consts['ext_signed_d3']},{consts['ext_signed_d4']}), CG(4,5,6,8,9) ok")
    print("RESULT: PASS")

    if args.write_constants:
        with open(os.path.abspath(__file__), "rb") as fh:
            sha = hashlib.sha256(fh.read()).hexdigest()
        payload = {
            "script": os.path.basename(__file__),
            "script_sha256": sha,
        }
        payload.update(consts)
        with open(args.write_constants, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2, sort_keys=True)
            fh.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
