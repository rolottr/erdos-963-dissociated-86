"""Finite probes for #963. All search decisions use integer arithmetic."""
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import sys


def require(ok, msg):
    if not ok:
        print("VIOLATION:", msg)
        raise SystemExit(10)


def independent(xs):
    sums = {0}
    for x in xs:
        shifted = {s + x for s in sums}
        if shifted & sums:
            return False
        sums.update(shifted)
    return True


def rank(xs):
    for k in range(len(xs), -1, -1):
        if any(independent(b) for b in itertools.combinations(xs, k)):
            return k
    raise RuntimeError("empty set missing")


def check_lower(xs, target):
    require(rank(xs) >= target, f"rank < {target} on {xs}")


def sign_test():
    for mask in range(1 << 9):
        a = tuple(i - 4 for i in range(9) if mask >> i & 1)
        p = {abs(x) for x in a if x}
        require(rank(a) == rank(sorted(p)), f"absolute values {a}")
        require(len(a).bit_length() - 1 <= rank(a), f"floor bound {a}")
    for d in range(201):
        for m in (2**d-1, 2**d, 2**d+1):
            for n in (2*m, 2*m+1):
                if n:
                    require(n.bit_length()-1 == m.bit_length(), f"log at {n}")


def reduce_row(row, basis):
    for pivot, b in basis:
        if row[pivot]:
            row = tuple(b[pivot]*x - row[pivot]*y for x, y in zip(row, b))
    return row


def clashes(n, k, circle=False, endpoint=False):
    # A bad k-subset has a ternary zero relation. Write x_i as
    # g_0 + ... + g_i with all gaps g_i positive and fix the overall sign.
    for subset in itertools.combinations(range(n), k):
        options = set()
        for e in itertools.product((-1, 0, 1), repeat=k):
            if e <= (0,)*k:
                continue
            row = tuple(sum(a for a, j in zip(e, subset) if j >= i) for i in range(n))
            # For a circle, m = 2*x_last + slack. Split slack zero and positive.
            bound = (k-1)//2 if circle else 0
            for z in range(-bound, bound+1):
                r = tuple(a+2*z for a in row)
                if circle and not endpoint:
                    r += (z,)
                if not any(r) or min(r) < 0 < max(r):
                    options.add(r)
        yield sorted(options)


def eliminate(groups, basis=()):
    for j, (pivot, b) in enumerate(basis):
        reduced = reduce_row(b, basis[j+1:])
        if min(reduced) >= 0 or max(reduced) <= 0:
            return 1
    best = None
    for group in groups:
        temp = []
        for row in group:
            r = reduce_row(row, basis)
            if not any(r):
                break
            if min(r) < 0 < max(r):
                temp.append(r)
        else:
            if not temp:
                return 1
            if best is None or len(temp) < len(best):
                best = temp
    require(best is not None, f"unresolved real branch {basis}")
    return 1 + sum(eliminate(groups, basis + ((next(i for i, x in enumerate(r) if x), r),))
                   for r in best)


def small_cases():
    values = []
    for d, length in enumerate((0, 1, 3, 6)):
        witness = tuple(range(1, length + 1))
        require(rank(witness) == d, f"witness {witness}")
        nodes = eliminate(list(clashes(length + 1, d + 1)))
        print(f"d={d} maximum={length}, fraction={length/2**d:.6f}, nodes={nodes}")
        values.append(length)
    return values


def circle_test():
    for k in range(2, 5):
        n = 2**(k-1)
        for endpoint in (False, True):
            nodes = eliminate(list(clashes(n, k, True, endpoint)))
            print(f"circle rank={k} classes={n} half-period={endpoint} nodes={nodes}")


def trie_test():
    # 16 complete subtrees with every descendant labelled by the block floor in 1/32 units.
    order = [0, 15, 14, 13, *range(1, 13)]
    require(sorted(order) == list(range(16)), "permutation")
    states = [(a, 22*a) for a in order]
    while len(states) > 1:
        states = [(min(a, b), min(a+y, b+x))
                  for (a, x), (b, y) in zip(states[::2], states[1::2])]
    cost = states[0][1]
    require(cost >= 32, "tree lower bound")
    print(f"trie depth=25 cost > {cost}/32 = {cost/32:.6f}")
    return cost


def pivot_minimum(p, x, d):
    costs = []
    for a in range(x):
        by_level = {}
        for y in p:
            residue = a*y % x
            for cost in (residue, x-residue):
                if 0 < cost < x:
                    power = cost & -cost
                    by_level[power] = min(cost, by_level.get(power, x))
        if len(by_level) >= d:
            costs.append(sum(sorted(by_level.values())[:d]))
    return min(costs, default=d*x)


def pivot_test():
    p = (5, 6, 7, 8, 9, 11, 13, 14)
    require(pivot_minimum(p, max(p), 3) == max(p), "fixed maximum obstruction")
    require(any(pivot_minimum(p, x, 3) < x for x in p), "alternate pivot")
    print("fixed maximum fails at cost 14/14 = 1.000000 even allowing both lifts")


def odd_test():
    for mask in range(1, 1 << 10):
        p = tuple(i+1 for i in range(10) if mask >> i & 1)
        while all(x % 2 == 0 for x in p):
            p = tuple(x//2 for x in p)
        odd = tuple(x for x in p if x % 2)
        even = tuple(x for x in p if not x % 2)
        require(rank(p) >= rank(even)+1, "odd extension")
        require(rank(odd) >= (len(odd)-1).bit_length()+1, "odd threshold")
        m = max(odd)
        folded = {min(x, m-x) for x in odd if x < m}
        require(len(folded)+1 == len(odd) and 0 not in folded, "fold injectivity")
    print("checked odd transfer for all nonempty subsets of [1,10]")


def split_witness(xs, coloring, size):
    for chosen in itertools.combinations(range(len(xs)), size):
        sums = {(0, 0)}
        for i in chosen:
            shifted = {(s+xs[i], c ^ (coloring >> i & 1)) for s,c in sums}
            if shifted & sums:
                break
            sums |= shifted
        else:
            return True
    return False


def rigidity_test():
    for xs in itertools.combinations(range(1,16,2), 5):
        for c in range(1, 31):
            require(split_witness(xs, c, 4), f"nonconstant coloring {xs} {c}")
    for c in range(1, 511):
        require(split_witness(tuple(range(1,18,2)), c, 5), f"nonconstant coloring {c}")
    print("rigidity checked all nonconstant colorings of 5 odds from [1,15] and first 9 odds")


def support_test():
    labels = (1, 13, 25, 27, 29, 35, 45)
    for k, expected in ((5, 32), (6, 63)):
        for b in itertools.combinations(labels, k):
            sums = {sum(t) for i in range(k+1) for t in itertools.combinations(b, i)}
            require(len(sums) == expected, f"support obstruction {b}")
    print(f"every five-subset has 32 sums and every six-subset has 63 sums on {labels}")


def self_test():
    for flag, code, marker in [("--plant", 10, "VIOLATION:"), ("--control", 0, "CONTROL_OK")]:
        result = subprocess.run([sys.executable, __file__, flag], capture_output=True, text=True)
        require(result.returncode == code and marker in result.stdout, f"self-test {flag}")
        print(result.stdout.strip())


def main():
    if "--self-test" in sys.argv:
        self_test()
        return
    if "--plant" in sys.argv or "--control" in sys.argv:
        check_lower((1, 2, 3), 3 if "--plant" in sys.argv else 2)
        print("CONTROL_OK")
        return
    sign_test()
    values = small_cases()
    rigidity_test()
    support_test()
    odd_test()
    circle_test()
    cost = trie_test()
    pivot_test()
    path = Path(__file__)
    manifest = {"script": path.name, "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                "constants": {"trie": str(cost), "maxima": ", ".join(map(str, values))}}
    path.with_name("constants.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print("checked signed subsets of [-4,4] and binary edges d=0..200")


if __name__ == "__main__":
    main()
