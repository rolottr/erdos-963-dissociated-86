#!/usr/bin/env python3
"""Finite arithmetic for single-block, rounding and balanced-code models.
Only the specified parameters are checked. No transfer or all-size theorem
is certified here. See PRIOR_WORK.md for the underlying constructions.
"""
from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
import sys

VIOLATION_EXIT = 10


class ViolationError(Exception):
    """Raised when a mathematical or certificate condition fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ViolationError(msg)


# =============================================================================
# 1. Single-block calculation: Geometric Single-Block Sharp Bounds (Exact Rational)
# =============================================================================

def g_exact(t: Fraction) -> Fraction:
    """Exact concave upper envelope g(t) = min_{c in Z>=0} (c + t / 2^(c+1))."""
    if t <= 4:
        return t / 2
    k = 2
    while Fraction(1 << (k + 1)) <= t:
        k += 1
    return Fraction(k - 1) + t / Fraction(1 << k)


def upper_root_minus_1(alpha: Fraction, m: int, denom: int = 10**7) -> Fraction:
    """Return exact rational u = p/denom >= alpha^(1/m) - 1, verified by (1+u)^m >= alpha."""
    an, ad = alpha.numerator, alpha.denominator
    # Integer binary search for smallest p >= 0 with (denom + p)^m * ad >= an * denom^m
    lo = 0
    hi = denom * ((an + ad - 1) // ad)
    rhs = an * pow(denom, m)
    while lo < hi:
        mid = (lo + hi) // 2
        if pow(denom + mid, m) * ad >= rhs:
            hi = mid
        else:
            lo = mid + 1
    u = Fraction(lo, denom)
    require((1 + u) ** m >= alpha, f"root upper bound invalid for alpha={alpha}, m={m}")
    return u


def check_single_block_bound(alpha: Fraction, C: Fraction, M: int = 512) -> Fraction:
    """Certify I(alpha, C) < 1 in exact rational arithmetic via Abel summation."""
    require(Fraction(1) < alpha <= Fraction(2), f"alpha out of (1, 2]: {alpha}")
    require(C > 0, f"C must be positive: {C}")
    require(Fraction(M) / C >= 4, f"M/C must be >= 4 for concavity tail: M={M}, C={C}")

    d1 = alpha - 1
    total = (2 - alpha) * g_exact(Fraction(1) / C) + d1 * g_exact(Fraction(2) / C)

    for m in range(2, M):
        um = upper_root_minus_1(alpha, m, denom=10**7)
        dg = g_exact(Fraction(m + 1) / C) - g_exact(Fraction(m) / C)
        require(dg >= 0, f"g not monotone at m={m}")
        total += um * dg

    # Tail for m >= M:
    # Since (1 + c/m)^m is increasing in m, (1 + c_tail/M)^M >= alpha implies
    # alpha^(1/m) - 1 <= c_tail / m for all m >= M.
    uM = upper_root_minus_1(alpha, M, denom=10**7)
    c_tail = uM * M
    require((1 + c_tail / M) ** M >= alpha, "tail constant c_tail failed exact power check")
    # For m/C >= 4, g((m+1)/C) - g(m/C) <= 2/m, so term <= 2*c_tail/m^2 <= 2*c_tail/(m*(m-1)).
    tail = Fraction(2) * c_tail / Fraction(M - 1)
    total += tail

    require(
        total < 1,
        f"Single-block bound failed: I({alpha}, {C}) <= {float(total):.6f} >= 1 "
        f"(exact {total.numerator}/{total.denominator})",
    )
    return total


def v2(n: int) -> int:
    require(n != 0, "v2(0) undefined")
    n = abs(n)
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def check_kraft_and_pivot_examples() -> dict:
    """Verify Kraft's 2-adic trie inequality and short_pivot_dissociated on concrete sets."""
    test_sets = [
        list(range(100, 141)),           # [100, 140] subset [100, sqrt(2)*100], size 41 >= 2^5
        list(range(1000, 1415, 3)),      # arithmetic progression in [1000, 1414]
        [100 + 2 * i + (i % 3) for i in range(32)],  # 32 elements in [100, 164]
        list(range(100, 200, 3)),        # 34 elements in [100, 200], size >= 2*2^4
    ]
    checked = 0
    for Q in test_sets:
        Q = sorted(set(Q))
        # Check Kraft inequality: sum_{a in Q} 2^{-s_Q(a)} <= 1
        kraft = Fraction(0)
        for a in Q:
            vals = {v2(a - b) for b in Q if b != a}
            kraft += Fraction(1, 1 << len(vals))
        require(kraft <= 1, f"Kraft inequality violated: {kraft} > 1 on set of size {len(Q)}")
        # Check short_pivot_dissociated produces a valid dissociated subset
        r = (len(Q)).bit_length() - 1
        best_pivot = None
        for a in Q:
            by_val = {}
            for b in Q:
                if b == a:
                    continue
                k = v2(a - b)
                dist = abs(a - b)
                if k not in by_val or dist < by_val[k][0]:
                    by_val[k] = (dist, b)
            cheapest = sorted(by_val.values())[:r]
            if len(cheapest) == r and sum(d for d, _ in cheapest) < a:
                B = [a] + [b for _, b in cheapest]
                require(is_dissociated(B), f"short_pivot_dissociated produced non-dissociated {B}")
                best_pivot = (a, len(B))
                break
        if max(Q) * max(Q) <= 2 * min(Q) * min(Q):
            require(best_pivot is not None, f"Half-dyadic set of size {len(Q)} lacked pivot of rank {r+1}")
        checked += 1
    return {"sets_checked": checked}


# =============================================================================
# 2. Exact-Rational Section 2.8 Budget at rho_bot <= 56/100
# =============================================================================

def check_prime_reciprocal_squares() -> tuple:
    """Certify sum_{p>=3 prime} 1/p^2 < 204/1000 and sum_{p>=2} 1/p^2 < 454/1000 exactly."""
    N = 1000
    sieve = [True] * (N + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(math.isqrt(N)) + 1):
        if sieve[i]:
            for j in range(i * i, N + 1, i):
                sieve[j] = False
    odd_sum = Fraction(0)
    for p in range(3, N + 1):
        if sieve[p]:
            odd_sum += Fraction(1, p * p)
    # Tail sum_{p > N} 1/p^2 < sum_{n = N+1}^inf 1/(n*(n-1)) = 1/N
    odd_upper = odd_sum + Fraction(1, N)
    all_upper = odd_upper + Fraction(1, 4)
    require(odd_upper < Fraction(204, 1000), f"odd prime sum {float(odd_upper)} >= 0.204")
    require(all_upper < Fraction(454, 1000), f"all prime sum {float(all_upper)} >= 0.454")
    return odd_upper, all_upper


def check_sec28_bot_budget(
    rho: Fraction = Fraction(55, 100),
    eps: Fraction = Fraction(1, 100),
    C_eff: Fraction = Fraction(9),
) -> dict:
    """Certify the exact rational Section 2.8 early + terminal cost on P_bot."""
    odd_p2, all_p2 = check_prime_reciprocal_squares()
    # Account for ceiling in |P_high| = ceil(eps*|P|) <= eps*|P| + 1, valid for |P| >= 10^6:
    rho_bot = rho / (Fraction(1) - eps - Fraction(1, 1000))
    require(rho_bot <= Fraction(56, 100), f"rho_bot={float(rho_bot):.5f} > 0.56")

    alpha_e = Fraction(1) - rho_bot * Fraction(204, 1000)
    alpha_t = Fraction(1) - rho_bot * Fraction(454, 1000)
    require(alpha_e >= Fraction(885, 1000), f"alpha_e={float(alpha_e):.5f} < 0.885")
    require(alpha_t >= Fraction(745, 1000), f"alpha_t={float(alpha_t):.5f} < 0.745")

    # Early-list 2nd-moment integral:
    # Q_k(z) = (z-k)(z-k-1)/(k*(k+1)) = a*z*(z-1) + b*z + c >= 1_{z=0} for all z in Z>=0
    bps = [Fraction(int(math.floor(100 * math.sqrt(k))), 100) for k in range(17)]
    early_unit = Fraction(0)
    for k in range(1, 17):
        l, u = bps[k - 1], bps[k]
        a = Fraction(1, k * (k + 1))
        b = Fraction(-2, k + 1)
        c = Fraction(1)
        # Verify Q_k(0) >= 1 and Q_k(z) >= 0 for all z in Z>=1 (roots at k and k+1)
        require(c == 1, "Q_k(0) != 1")
        for z in (1, k, k + 1, k + 2):
            val = a * z * (z - 1) + b * z + c
            require(val >= 0, f"Q_{k}({z}) < 0")
        early_unit += a * (u**5 - l**5) / 5 + b * (u**3 - l**3) / 3 + c * (u - l)
    # Tail x >= 4: Cantelli (1 - z/lam)^2 gives <= 1/x^2, integral from 4 to inf is 1/4
    early_unit += Fraction(1, 4)

    # Geometric sum 1/(1 - 1/sqrt(2)) = 2 + sqrt(2) < 341422/100000 (check (141422/100000)^2 > 2)
    geom_up = Fraction(341422, 100000)
    require((geom_up - 2) ** 2 > 2, "geom_up not upper bound on 2+sqrt(2)")

    # s_0^2 = 16 * alpha_e * C_eff; find exact rational lower bound s0_lo <= sqrt(s_0^2)
    s0_sq = Fraction(16) * Fraction(885, 1000) * C_eff
    s0_lo = Fraction(int(math.floor(math.sqrt(float(s0_sq)) * 100000)), 100000)
    require(s0_lo * s0_lo <= s0_sq, "s0_lo exceeds sqrt(s0_sq)")
    early_cost = early_unit * geom_up / s0_lo

    # Terminal-list 2nd-moment integral on 22 rational intervals with exact majorant verification!
    D_t = Fraction(16) * Fraction(745, 1000) * C_eff
    w_full = [Fraction(3), Fraction(2), Fraction(10, 7), Fraction(1), Fraction(4, 7)]
    grid = [
        Fraction(0), Fraction(1, 30), Fraction(1, 15), Fraction(1, 10), Fraction(2, 15),
        Fraction(1, 6), Fraction(1, 5), Fraction(7, 30), Fraction(4, 15), Fraction(3, 10),
        Fraction(1, 3), Fraction(11, 30), Fraction(2, 5), Fraction(13, 30), Fraction(7, 15),
        Fraction(1, 2), Fraction(11, 20), Fraction(3, 5), Fraction(13, 20), Fraction(7, 10),
        Fraction(4, 5), Fraction(9, 10), Fraction(1),
    ]
    term_cost = Fraction(0)
    for idx in range(len(grid) - 1):
        l, u = grid[idx], grid[idx + 1]
        wl = [wz if l * wz < 1 else Fraction(0) for wz in w_full]
        mid_lam = float(D_t * ((l + u) / 2) ** 2)
        a, b, c = _find_and_certify_quad(wl, mid_lam)
        # Re-verify Q(z) >= wl(z) for all integers z >= 0 in exact Fraction arithmetic!
        for z in range(5):
            require(a * z * (z - 1) + b * z + c >= wl[z], f"Terminal Q<{wl[z]} at z={z}")
        if a > 0:
            # Minimum of a*z^2 + (b-a)*z + c occurs at z0 = (a - b) / (2a)
            z0 = (a - b) / (2 * a)
            zf = int(math.floor(float(z0)))
            # Check integer bracket around z0 and z=5:
            # Verify zf <= z0 <= zf + 1 in exact Fraction
            while Fraction(zf) > z0:
                zf -= 1
            while Fraction(zf + 1) < z0:
                zf += 1
            for z in (5, max(5, zf), max(5, zf + 1)):
                require(a * z * (z - 1) + b * z + c >= 0, f"Terminal Q<0 at z={z}")
        else:
            require(a == 0 and b >= 0 and c >= 0, "Invalid linear majorant")
        # Exact polynomial integral of a*D_t^2*h^4 + b*D_t*h^2 + c on [l, u]
        seg = a * D_t * D_t * (u**5 - l**5) / 5 + b * D_t * (u**3 - l**3) / 3 + c * (u - l)
        require(seg >= 0, "Negative segment integral")
        term_cost += seg

    bot_cost = early_cost + term_cost
    require(
        bot_cost < Fraction(970, 1000),
        f"P_bot budget {float(bot_cost):.6f} >= 0.970",
    )
    return {
        "alpha_e": alpha_e,
        "alpha_t": alpha_t,
        "early_unit": early_unit,
        "early_cost": early_cost,
        "term_cost": term_cost,
        "bot_cost": bot_cost,
        "odd_p2_upper": odd_p2,
        "all_p2_upper": all_p2,
    }


def _find_and_certify_quad(wh, lam_f: float):
    """Find best exact-Fraction quadratic majorant Q(z) = a*z*(z-1) + b*z + c >= wh(z)."""
    K = len(wh)

    def w(z: int) -> Fraction:
        return wh[z] if z < K else Fraction(0)

    max_w = max(wh)
    best_val = float(max_w) + 1.0
    best_abc = (Fraction(0), Fraction(0), max_w)
    max_z = max(K + 4, int(lam_f) + 12)
    cands = []
    for i in range(K):
        if w(i) == 0:
            continue
        for k in range(K, max_z):
            a = w(i) / Fraction((i - k) * (i - k - 1))
            if a >= 0:
                cands.append((a, -2 * k * a, k * (k + 1) * a))
    for i in range(K):
        for j in range(i + 1, K):
            wi, wj = w(i), w(j)
            if wi == 0 and wj == 0:
                continue
            for k in range(K, max_z):
                a = wi / Fraction((i - j) * (i - k)) + wj / Fraction((j - i) * (j - k))
                if a < 0:
                    continue
                B = -wi * Fraction(j + k, (i - j) * (i - k)) - wj * Fraction(i + k, (j - i) * (j - k))
                c = wi * Fraction(j * k, (i - j) * (i - k)) + wj * Fraction(i * k, (j - i) * (j - k))
                cands.append((a, B + a, c))
    for i in range(K):
        for j in range(i + 1, K):
            for l in range(j + 1, K):
                wi, wj, wl_v = w(i), w(j), w(l)
                a = (
                    wi / Fraction((i - j) * (i - l))
                    + wj / Fraction((j - i) * (j - l))
                    + wl_v / Fraction((l - i) * (l - j))
                )
                if a < 0:
                    continue
                B = (
                    -wi * Fraction(j + l, (i - j) * (i - l))
                    - wj * Fraction(i + l, (j - i) * (j - l))
                    - wl_v * Fraction(i + j, (l - i) * (l - j))
                )
                c = (
                    wi * Fraction(j * l, (i - j) * (i - l))
                    + wj * Fraction(i * l, (j - i) * (j - l))
                    + wl_v * Fraction(i * j, (l - i) * (l - j))
                )
                cands.append((a, B + a, c))
    for a, b, c in cands:
        ok = True
        for z in range(K):
            if a * z * (z - 1) + b * z + c < w(z):
                ok = False
                break
        if not ok:
            continue
        if a > 0:
            z0 = (a - b) / (2 * a)
            zf = int(math.floor(float(z0)))
            while Fraction(zf) > z0:
                zf -= 1
            while Fraction(zf + 1) < z0:
                zf += 1
            for z in (K, max(K, zf), max(K, zf + 1)):
                if a * z * (z - 1) + b * z + c < 0:
                    ok = False
                    break
        else:
            if b < 0 or a * K * (K - 1) + b * K + c < 0:
                ok = False
        if ok:
            val = float(a) * lam_f * lam_f + float(b) * lam_f + float(c)
            if val < best_val:
                best_val = val
                best_abc = (a, b, c)
    return best_abc


# =============================================================================
# 3. Sampled budget inequalities
# =============================================================================

def icbrt_floor(n: int) -> int:
    """Exact integer floor cube root."""
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def ceil_log2(n: int) -> int:
    require(n >= 1, "ceil_log2 requires n >= 1")
    return (n - 1).bit_length()


def q_ratio_upper(r: int, ladder: str) -> Fraction:
    """Exact rational upper bound on q / 2^r from Lean-verified balanced modular codes."""
    if ladder == "erdos1b":
        # Reflected-graph bound (Alexeev, Erdos1b.reflectedModulus_bound):
        # For any k, s >= 1 with (2*s + 2)*(k + 1) + 1 <= r:
        #   q / 2^r <= 1/(k + 3) + (k + 2)/(6*(s + 2))
        k0 = icbrt_floor((3 * r) // 2)
        best = None
        for dk in (-2, -1, 0, 1, 2):
            k = max(1, k0 + dk)
            s = (r - 1) // (2 * (k + 1)) - 1
            if s < 1:
                continue
            r0 = (2 * s + 2) * (k + 1) + 1
            require(r0 <= r, "Erdos1b size exceeded r")
            val = Fraction(1, k + 3) + Fraction(k + 2, 6 * (s + 2))
            if best is None or val < best:
                best = val
        require(best is not None, f"No valid Erdos1b parameters for r={r}")
        return best
    elif ladder == "ozols":
        # Ozols 1D averaging ladder (Astra963.Moduli.good_of_cube):
        # For D = floor(r^(1/3)) >= 2, D^3 <= r => q / 2^r <= 2 / D
        D = icbrt_floor(r)
        require(D >= 2 and D**3 <= r, f"Ozols ladder requires r >= 8, got {r}")
        return Fraction(2, D)
    else:
        raise ViolationError(f"Unknown ladder: {ladder}")


def check_fusion_at_h(
    h_prime: int,
    C_target: Fraction,
    t0: int,
    ladder: str,
    bot_budget: Fraction,
    eps: Fraction = Fraction(1, 100),
) -> dict:
    """Verify all exact-rational Fusion inequalities at a single post-descent rank h'."""
    L = ceil_log2(h_prime)
    t = 3 * L + t0
    r = h_prime - t
    require(r > 1000, f"r={r} too small")

    qr = q_ratio_upper(r, ladder)

    # Condition 1: C_eff >= 9 on P_bot!
    # |P_bot| >= (1 - eps - 10^-6) * C_target * 2^{h'} (conservatively (1 - eps - 10^-3) * C_target * 2^{h'})
    # Q * 2^{t-1} = (t + 1) * q * 2^{t-1} <= (t + 1) * qr * 2^{h' - 1}
    # So C_eff = |P_bot| / (Q * 2^{t-1}) >= 2 * (1 - eps - 1/1000) * C_target / ((t + 1) * qr)
    one_minus_eps = Fraction(1) - eps - Fraction(1, 1000)
    C_eff_lo = Fraction(2) * one_minus_eps * C_target / (Fraction(t + 1) * qr)
    require(
        C_eff_lo >= 9,
        f"Fusion C_eff failed at h'={h_prime} ({ladder}): C_eff_lo={float(C_eff_lo):.5f} < 9",
    )

    # Condition 2: Zero-Sieve Narrow-U Variance Lemma & Upper Budget!
    # Check narrow-U variance constant v_U <= 38/10:
    # sum_{y1 < y2 in U} 1/b^2 <= |U| * (2*ln(2)*h'/r + 1/|U|)
    # Using exact rational ln(2) < 69315/100000 and 1/|U| < 1/1000:
    ln2_up = Fraction(69315, 100000)
    v_U = Fraction(1) + Fraction(2) * (Fraction(2) * ln2_up * Fraction(h_prime, r) + Fraction(1, 1000))
    require(v_U <= Fraction(38, 10), f"v_U={float(v_U):.5f} > 3.80")

    # Upper budget squared:
    # u_cost = r * (pi * sqrt(v_U) / 4) * sqrt(Q / |U|)
    # Using exact rational pi < 31416/10000:
    #   u_cost^2 <= r^2 * (pi_up^2 * v_U / 16) * (Q / |U|)
    # And Q / |U| <= (t + 1) * qr * D_dyad * S_sl / (eps * C_target * 2^t)
    pi_up = Fraction(31416, 10000)
    D_dyad = ceil_log2(h_prime + 1)
    # S_sl = ceil(r / (198/100)) + 1 = ceil(50*r / 99) + 1
    S_sl = (50 * r + 98) // 99 + 1

    u_cost_sq = (
        Fraction(r * r)
        * (pi_up * pi_up * v_U / Fraction(16))
        * Fraction((t + 1) * D_dyad * S_sl)
        * qr
        / (eps * C_target * Fraction(1 << t))
    )

    # Error margin: bot_budget + u_cost + 1/1000 < 1  <=>  u_cost < 1 - bot_budget - 1/1000
    u_cap = Fraction(1) - bot_budget - Fraction(1, 1000)
    require(u_cap > 0, f"No positive margin left for U: bot_budget={float(bot_budget):.6f}")
    require(
        u_cost_sq < u_cap * u_cap,
        f"Upper budget failed at h'={h_prime} ({ladder}): "
        f"u_cost <= {math.sqrt(float(u_cost_sq)):.6f} >= u_cap={float(u_cap):.6f}",
    )
    return {
        "h_prime": h_prime,
        "L": L,
        "t": t,
        "r": r,
        "C_eff_lo": C_eff_lo,
        "u_cost_up": math.sqrt(float(u_cost_sq)),
        "total_up": float(bot_budget) + math.sqrt(float(u_cost_sq)) + 0.001,
    }


def check_budget_samples(
    name: str,
    L0: int,
    C_target: Fraction,
    t0: int,
    ladder: str,
    bot_budget: Fraction,
) -> dict:
    """Test samples for h_0 = 2^L0 across descent base, all corners 2^L+1 (L=L0..64), and 2^100."""
    rho = Fraction(55, 100)
    # Compute exact max potential-descent steps K such that C_target * (2*rho)^K >= 4
    K = 0
    pot = C_target
    while pot < 4:
        pot *= 2 * rho
        K += 1
    require(C_target * (2 * rho) ** K >= 4, "Potential descent termination failed")

    h0 = 1 << L0
    # Test worst base point h0 - K, exact h0, every jump corner 2^L + 1 for L in [L0, 64], and 2^100
    probes = [h0 - K, h0] + [(1 << L) + 1 for L in range(L0, 65)] + [1 << 100]
    worst_ceff = None
    worst_tot = 0.0
    for hp in probes:
        res = check_fusion_at_h(hp, C_target, t0, ladder, bot_budget)
        if worst_ceff is None or res["C_eff_lo"] < worst_ceff:
            worst_ceff = res["C_eff_lo"]
        if res["total_up"] > worst_tot:
            worst_tot = res["total_up"]

    return {
        "name": name,
        "L0": L0,
        "h0": h0,
        "K": K,
        "t0": t0,
        "ladder": ladder,
        "probes_checked": len(probes),
        "min_C_eff_lo": float(worst_ceff),
        "max_total_budget_up": worst_tot,
    }


# =============================================================================
# 4. Track 1: Small-Case Exact Audit (M(3)=3, M(4)=6, S_13, S_24)
# =============================================================================

def is_dissociated(B) -> bool:
    sums = {0}
    for x in B:
        new_sums = {s + x for s in sums}
        if new_sums & sums:
            return False
        sums |= new_sums
    return True


def has_dissociated_k(S, k: int) -> bool:
    """Exact bitmask DFS checking whether integer set S has a dissociated k-subset."""
    S = sorted(S)
    n = len(S)
    if k == 0:
        return True
    if n < k:
        return False

    def dfs(start: int, depth: int, mask: int) -> bool:
        if depth == k:
            return True
        if n - start < k - depth:
            return False
        for i in range(start, n):
            x = S[i]
            shifted = mask << x
            if shifted & mask:
                continue
            if dfs(i + 1, depth + 1, mask | shifted):
                return True
        return False

    return dfs(0, 0, 1)


def check_track1_small_cases(S13=None, S24=None) -> dict:
    """Verify M(3)>=3, M(4)>=6, S_13 has no diss-5, S_24 has no diss-6, plus controls."""
    if S13 is None:
        S13 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]
    if S24 is None:
        S24 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 27]

    require(len(set(S13)) == len(S13) and all(x > 0 for x in S13), "S13 not distinct positive ints")
    require(len(set(S24)) == len(S24) and all(x > 0 for x in S24), "S24 not distinct positive ints")

    require(not has_dissociated_k([1, 2, 3], 3), "{1,2,3} unexpectedly had diss-3")
    require(has_dissociated_k([1, 2, 3, 4], 3), "{1..4} unexpectedly lacked diss-3")
    require(not has_dissociated_k([1, 2, 3, 4, 5, 6], 4), "{1..6} unexpectedly had diss-4")
    require(has_dissociated_k([1, 2, 3, 4, 5, 6, 7], 4), "{1..7} unexpectedly lacked diss-4")

    require(not has_dissociated_k(S13, 5), f"S13 (size {len(S13)}) contains a dissociated 5-subset")
    require(has_dissociated_k(S13 + [11], 5), "Negative control S13 U {11} lacked diss-5")
    require(not has_dissociated_k(S24, 6), f"S24 (size {len(S24)}) contains a dissociated 6-subset")
    require(has_dissociated_k(S24 + [22], 6), "Negative control S24 U {22} lacked diss-6")
    return {"S13_size": len(S13), "S24_size": len(S24)}


# =============================================================================
# Main & Direction-Aware Self-Test
# =============================================================================

def run_full_verification(write_constants: bool = True) -> dict:
    # 1. Single-block calculation
    alpha_half = Fraction(283, 200)
    require(alpha_half * alpha_half > 2, "alpha_half not > sqrt(2)")
    i_half_dyadic = check_single_block_bound(alpha_half, Fraction(1), M=512)
    i_dyadic_2 = check_single_block_bound(Fraction(2), Fraction(2), M=256)
    i_dyadic_185 = check_single_block_bound(Fraction(2), Fraction(37, 20), M=512)
    kraft_info = check_kraft_and_pivot_examples()

    print(
        f"[Single block] Half-dyadic [u, 1.415u] (> sqrt(2)): "
        f"I(283/200, 1) <= {float(i_half_dyadic):.6f} < 1 (PASS)"
    )
    print(
        f"[Single block] Full dyadic [u, 2u] at C=2:          "
        f"I(2, 2) <= {float(i_dyadic_2):.6f} < 1 (PASS)"
    )
    print(
        f"[Single block] Full dyadic [u, 2u] at C=1.85:       "
        f"I(2, 37/20) <= {float(i_dyadic_185):.6f} < 1 (PASS)"
    )

    # 2. Exact Section 2.8 P_bot budget
    sec28 = check_sec28_bot_budget()
    print(
        f"[Sec 2.8 Exact] rho_bot<=0.56, C_eff=9: "
        f"early={float(sec28['early_cost']):.6f} + term={float(sec28['term_cost']):.6f} "
        f"= {float(sec28['bot_cost']):.6f} < 0.970 (PASS)"
    )

    # 3. Sampled budget inequalities
    t_parts_e1b = check_budget_samples(
        "parts.ii (Erdos1b)", 32, Fraction(1, 2), 20, "erdos1b", sec28["bot_cost"]
    )
    t_pos_e1b = check_budget_samples(
        "variants.positive (Erdos1b)", 29, Fraction(1), 20, "erdos1b", sec28["bot_cost"]
    )
    t_parts_oz = check_budget_samples(
        "parts.ii (Ozols ladder)", 34, Fraction(1, 2), 20, "ozols", sec28["bot_cost"]
    )
    t_pos_oz = check_budget_samples(
        "variants.positive (Ozols ladder)", 31, Fraction(1), 20, "ozols", sec28["bot_cost"]
    )
    for tr in (t_parts_e1b, t_pos_e1b, t_parts_oz, t_pos_oz):
        print(
            f"[Budget samples] {tr['name']:32s}: base h = 2^{tr['L0']} ({tr['h0']:,}), "
            f"K={tr['K']}, min_C_eff={tr['min_C_eff_lo']:.3f} >= 9, "
            f"max_budget={tr['max_total_budget_up']:.5f} < 1 ({tr['probes_checked']} probes PASS)"
        )

    # 4. Track 1 small-case audit
    t1 = check_track1_small_cases()
    print(
        f"[Track 1 Audit] M(3)=3, M(4)=6, |S_13|={t1['S13_size']} (no diss-5), "
        f"|S_24|={t1['S24_size']} (no diss-6, f(49)<=5, far below 32) (PASS)"
    )

    summary = {
        "I_HALF_DYADIC_UPPER": f"{float(i_half_dyadic):.6f}",
        "I_DYADIC_C2_UPPER": f"{float(i_dyadic_2):.6f}",
        "I_DYADIC_C185_UPPER": f"{float(i_dyadic_185):.6f}",
        "SEC28_EARLY_COST": f"{float(sec28['early_cost']):.6f}",
        "SEC28_TERM_COST": f"{float(sec28['term_cost']):.6f}",
        "SEC28_BOT_BUDGET": f"{float(sec28['bot_cost']):.6f}",
        "PARTS_II_ERDOS1B_EXP": str(t_parts_e1b["L0"]),
        "PARTS_II_ERDOS1B_H0": f"{t_parts_e1b['h0']:,}",
        "PARTS_II_ERDOS1B_MIN_CEFF": f"{t_parts_e1b['min_C_eff_lo']:.3f}",
        "PARTS_II_ERDOS1B_MAX_BUDGET": f"{t_parts_e1b['max_total_budget_up']:.5f}",
        "VARIANTS_POS_ERDOS1B_EXP": str(t_pos_e1b["L0"]),
        "VARIANTS_POS_ERDOS1B_H0": f"{t_pos_e1b['h0']:,}",
        "PARTS_II_OZOLS_EXP": str(t_parts_oz["L0"]),
        "PARTS_II_OZOLS_H0": f"{t_parts_oz['h0']:,}",
        "VARIANTS_POS_OZOLS_EXP": str(t_pos_oz["L0"]),
        "VARIANTS_POS_OZOLS_H0": f"{t_pos_oz['h0']:,}",
        "EXP_DIFFERENCE_BITS_ERDOS1B": str(163 - t_parts_e1b["L0"]),
        "EXP_DIFFERENCE_BITS_OZOLS": str(163 - t_parts_oz["L0"]),
        "TRACK1_S13_SIZE": str(t1["S13_size"]),
        "TRACK1_S24_SIZE": str(t1["S24_size"]),
        "KRAFT_SETS_CHECKED": str(kraft_info["sets_checked"]),
    }

    if write_constants:
        script_path = os.path.abspath(__file__)
        with open(script_path, "rb") as fh:
            sha = hashlib.sha256(fh.read()).hexdigest()
        payload = {"script": os.path.basename(script_path), "script_sha256": sha}
        payload.update(summary)
        out_path = os.path.join(os.path.dirname(script_path), "constants.json")
        with open(out_path, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2, sort_keys=True)
            fh.write("\n")

    print("ALL_CHECKS_PASSED")
    return summary


def run_self_test() -> int:
    """Direction-aware planted violations + restored positive control."""
    planted_cases = [
        (
            "theorem1_too_wide_half_dyadic",
            lambda: check_single_block_bound(Fraction(145, 100), Fraction(1), M=128),
        ),
        (
            "theorem2_threshold_too_small_2_29",
            lambda: check_fusion_at_h(
                1 << 29, Fraction(1, 2), 22, "erdos1b", Fraction(983, 1000)
            ),
        ),
        (
            "track1_planted_diss5_in_S13_plus_11",
            lambda: check_track1_small_cases(
                S13=[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15]
            ),
        ),
    ]

    for label, fn in planted_cases:
        caught = False
        try:
            fn()
        except ViolationError as exc:
            caught = True
            print(f"VIOLATION: [{label}] {exc}")
        if not caught:
            print(f"SELF_TEST_FAILED: planted fault [{label}] was NOT caught!")
            return 1

    # Positive control: run full verification (without overwriting constants.json)
    run_full_verification(write_constants=False)
    print("CONTROL_OK")
    return 0


def main() -> int:
    if "--plant-fault" in sys.argv:
        try:
            check_single_block_bound(Fraction(145, 100), Fraction(1), M=128)
        except ViolationError as exc:
            print(f"VIOLATION: [planted_fault_cli] {exc}")
            return VIOLATION_EXIT
        return 1

    if "--self-test" in sys.argv:
        return run_self_test()

    try:
        run_full_verification(write_constants=True)
        return 0
    except ViolationError as exc:
        print(f"VIOLATION: {exc}")
        return VIOLATION_EXIT


if __name__ == "__main__":
    raise SystemExit(main())
