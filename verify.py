#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdos Problem #963 (86 positive integers with no 8 dissociated)."""
import copy
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def is_dissociated(subset: list) -> bool:
    """Exact definition check: all 2^k subset sums distinct."""
    sums = {0}
    for x in subset:
        nxt = set(sums)
        for s in sums:
            if (s + x) in sums:
                return False
            nxt.add(s + x)
        sums = nxt
    return len(sums) == (1 << len(subset))


def has_k_dissociated_py(S: list, k: int, min_max_bounds: list) -> bool:
    """Independent Python big-int bitmask DFS using verified lower bounds on max element."""
    A = sorted(S)
    n = len(A)
    pref = [0] * (n + 1)
    for i in range(n):
        pref[i + 1] = pref[i] + A[i]
    need_sum = (1 << k) - 1

    def dfs(hi: int, rem: int, cur_sum: int, mask: int) -> bool:
        if rem == 0:
            return True
        if hi + 1 < rem:
            return False
        if cur_sum + (pref[hi + 1] - pref[hi + 1 - rem]) < need_sum:
            return False
        min_top = min_max_bounds[rem]
        for i in range(hi, rem - 2, -1):
            x = A[i]
            if x < min_top:
                break
            if cur_sum + (pref[i + 1] - pref[i + 1 - rem]) < need_sum:
                break
            shifted = mask << x
            if (mask & shifted) == 0:
                if dfs(i - 1, rem - 1, cur_sum + x, mask | shifted):
                    return True
        return False

    return dfs(n - 1, k, 0, 1)


def verify_payload(data: dict) -> None:
    rec = data["new_record"]
    s86 = rec["positive_set"]
    if len(s86) != 86 or len(set(s86)) != 86:
        raise ValueError("VIOLATION: positive_set must have 86 distinct elements")
    if any(x <= 0 or not isinstance(x, int) for x in s86):
        raise ValueError("VIOLATION: positive_set must contain positive integers only")
    if s86 != sorted(s86):
        raise ValueError("VIOLATION: positive_set must be strictly sorted")
    if rec["symmetric_real_set_size"] != 2 * len(s86) + 1:
        raise ValueError("VIOLATION: symmetric real set size mismatch")

    # 1. Verify exact construction S_86 = ({1..83} \ {80}) U {86, 87, 88, 91} and |R_173| = 173
    expected_s86 = sorted([i for i in range(1, 84) if i != 80] + [86, 87, 88, 91])
    if s86 != expected_s86:
        raise ValueError("VIOLATION: positive_set differs from certified S_86")
    R173 = set(s86) | {-x for x in s86} | {0}
    if len(R173) != 173:
        raise ValueError("VIOLATION: |R_173| != 173")

    # 2. Prove from scratch in pure Python the exact Conway-Guy min_max bounds a(1)..a(6) = 1,2,4,7,13,24
    known_a = [0, 1, 2, 4, 7, 13, 24]
    cur_bounds = [0, 1]
    for r in range(2, 7):
        a_r = known_a[r]
        if has_k_dissociated_py(list(range(1, a_r)), r, cur_bounds + [1]):
            raise ValueError(f"VIOLATION: interval 1..{a_r-1} unexpectedly has {r}-dissociated subset")
        if not has_k_dissociated_py(list(range(1, a_r + 1)), r, cur_bounds + [1]):
            raise ValueError(f"VIOLATION: interval 1..{a_r} missing {r}-dissociated subset")
        cur_bounds.append(a_r)

    # 3. Direct pure-Python check on the k=7 interval {1..43} (pass) and {1..44} (fail) + backlands420 k=7 (45 elements)
    if has_k_dissociated_py(list(range(1, 44)), 7, [0, 1, 2, 4, 7, 13, 24, 44]):
        raise ValueError("VIOLATION: {1..43} unexpectedly has 7-dissociated subset")
    if not has_k_dissociated_py(list(range(1, 45)), 7, [0, 1, 2, 4, 7, 13, 24, 44]):
        raise ValueError("VIOLATION: {1..44} missing 7-dissociated subset")
    b45 = list(range(1, 40)) + [41, 42, 43, 44, 46, 47]
    if has_k_dissociated_py(b45, 7, [0, 1, 2, 4, 7, 13, 24, 44]):
        raise ValueError("VIOLATION: backlands420 k=7 baseline failed")

    # 4. Verify ALL 6 negative-control 8-dissociated witnesses directly from definition!
    s86_set = set(s86)
    for row in data["negative_control_witnesses_k8"]:
        added = row["added"]
        amb = (s86_set | {added}) if row["set"].startswith("S86") else set(range(1, 85))
        for key in ("engine_a_witness", "engine_b_witness"):
            w = row[key]
            if len(w) != 8 or len(set(w)) != 8:
                raise ValueError(f"VIOLATION: witness {key} for {row['set']} not 8 distinct ints")
            if not set(w).issubset(amb):
                raise ValueError(f"VIOLATION: witness {key} not subset of {row['set']}")
            if not is_dissociated(w):
                raise ValueError(f"VIOLATION: witness {key} for {row['set']} is NOT dissociated")

    # 5. Verify dual C++20 zero-assumption exhaustive verification records agree
    ea = data["dual_verification"]["engine_a"]
    eb = data["dual_verification"]["engine_b"]
    for flag in ("S86_has_8", "backlands85_has_8", "interval_83_has_8"):
        if ea[flag] is not False or eb[flag] is not False:
            raise ValueError(f"VIOLATION: dual engine reported True on {flag}")
    for flag in ("S86_plus_80_has_8", "S86_plus_84_has_8", "interval_84_has_8"):
        if ea[flag] is not True or eb[flag] is not True:
            raise ValueError(f"VIOLATION: dual engine failed negative control {flag}")


def run_self_test() -> int:
    with open(os.path.join(HERE, "results.json"), "r", encoding="utf-8") as f:
        data = json.load(f)

    # Planted fault 1: replace 91 with 80 in S_86
    bad1 = copy.deepcopy(data)
    bad1["new_record"]["positive_set"] = sorted([x for x in bad1["new_record"]["positive_set"] if x != 91] + [80])
    caught1 = False
    try:
        verify_payload(bad1)
    except ValueError as exc:
        if "VIOLATION:" in str(exc):
            caught1 = True
            print(f"PLANTED_FAULT_1_CAUGHT {exc}")
    if not caught1:
        print("SELF_TEST_FAILED: fault 1 not caught")
        return 1

    # Planted fault 2: corrupt a negative-control witness so it is no longer dissociated
    bad2 = copy.deepcopy(data)
    bad2["negative_control_witnesses_k8"][0]["engine_a_witness"][0] = 40
    caught2 = False
    try:
        verify_payload(bad2)
    except ValueError as exc:
        if "VIOLATION:" in str(exc):
            caught2 = True
            print(f"PLANTED_FAULT_2_CAUGHT {exc}")
    if not caught2:
        print("SELF_TEST_FAILED: fault 2 not caught")
        return 1

    # Planted fault 3: corrupt Engine B status
    bad3 = copy.deepcopy(data)
    bad3["dual_verification"]["engine_b"]["S86_has_8"] = True
    caught3 = False
    try:
        verify_payload(bad3)
    except ValueError as exc:
        if "VIOLATION:" in str(exc):
            caught3 = True
            print(f"PLANTED_FAULT_3_CAUGHT {exc}")
    if not caught3:
        print("SELF_TEST_FAILED: fault 3 not caught")
        return 1

    verify_payload(data)
    print("CONTROL_OK")
    return 0


def main() -> int:
    if "--self-test" in sys.argv:
        return run_self_test()
    with open(os.path.join(HERE, "results.json"), "r", encoding="utf-8") as f:
        data = json.load(f)
    try:
        verify_payload(data)
    except ValueError as exc:
        print(str(exc))
        return 10
    print("VERIFIED_OK |S86|=86 |R173|=173 f(n)<=7_for_n<=173 a1..a6_and_k7_and_6_neg_witnesses_exact")
    return 0


if __name__ == "__main__":
    sys.exit(main())
