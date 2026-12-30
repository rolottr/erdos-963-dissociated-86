"""Finite counterexamples to candidate structural lemmas for Erdős #963(ii)."""
import hashlib
from itertools import combinations as choose, product
import json
from math import gcd
from pathlib import Path
import subprocess
import sys


def need(ok, what):
    if not ok:
        print("VIOLATION:", what)
        raise SystemExit(10)


def independent(labels):
    sums = 1
    for x in labels:
        if sums & (sums << x):
            return False
        sums |= sums << x
    return True


def exact_dimension(a, d):
    need(all(x > 0 and x % 2 for x in a) and len(set(a)) == len(a), "positive odds")
    need(any(independent(b) for b in choose(a, d)), "dimension too small")
    need(not any(independent(b) for b in choose(a, d+1)), "dimension too large")


def rows(a, b):
    sums = {0}
    for x in b:
        sums.update({x+s for s in sums})
    need(len(sums) == 2**len(b), "not a basis")
    columns = sorted(s for s in sums if 2*s < sum(b))
    need(2*len(columns) == len(sums), "complementary pairs")
    return [[int(s+x in sums)-int(s-x in sums) for s in columns] for x in a]


def matrix_rank(matrix):
    pivots = {}
    for row in matrix:
        v = row[:]
        for j in range(len(row)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = v
                break
            u = pivots[j]
            v = [u[j]*x-v[j]*y for x,y in zip(v,u)]
            factor = gcd(*v)
            if factor > 1:
                v = [t//factor for t in v]
    return len(pivots)


def endpoint_test():
    a = (1,3,5,9,11,13,15,17,19,23,29,31,33,35,39,43,47,51,53,55,57)
    b = (23,39,47,53,55,57)
    exact_dimension(a, len(b))
    top = [c for c in choose(a, len(b)) if sum(c) >= sum(b) and independent(c)]
    need(top == [b], "maximum sum basis")
    mat = rows(a, b)
    r = matrix_rank(mat)
    need(r == len(a)-1, "rank of maximum sum basis")
    coeff = {13:1, 17:-1, 29:1, 33:-1, 53:-1, 57:1}
    need(all(sum(coeff.get(x,0)*v for x,v in zip(a,col)) == 0 for col in zip(*mat)),
         "explicit null vector")
    for x,y in product(b, sorted(set(a)-set(b))):
        c = sorted(set(b)-{x} | {y})
        if independent(c) and matrix_rank(rows(a,c)) == len(a):
            print(f"maximum sum basis rank {r}/{len(a)}, full rank by swapping {x} to {y}")
            return r, x, y
    need(False, "no improving exchange")


def split_test():
    a = (57,55,51,49,45,*range(39,0,-2))
    exact_dimension(a, 6)
    count = 0

    def assign(i, red, blue):
        nonlocal count
        count += 1
        need(i < len(a), "valid two-coloring")
        x = a[i]
        for current, other in ((red,blue), (blue,red)):
            # An entry stores a size and the bitset of all corresponding sums.
            more = []
            for k, s in current:
                if not s & (s << x):
                    if k == 5:
                        break
                    more.append((k+1, s | (s << x)))
            else:
                assign(i+1, current+more, other)
            if i == 0:
                break

    assign(0, [(0,1)], [(0,1)])
    print(f"rank-six two-coloring excluded, {count} partial colorings")
    return count


def modular_independent(b, modulus):
    sums = {0}
    for x in b:
        new = {(y+x) % modulus for y in sums}
        if new & sums:
            return False
        sums.update(new)
    return True


def lift_test():
    # A smaller d=3 example.
    a = (1,5,7,11,15)
    p = (1,5,7)
    need({min(x,16-x) for x in a} == set(p), "folded pool")
    need(modular_independent(p,16), "projected basis")
    for x in (1,5):
        rem = [v for v in p if v != x]
        need(any((2*x-s*rem[0]-t*rem[1]) % 16 == 0 for s,t in product((-1,0,1), repeat=2)),
             "strong pivot test")
    need(modular_independent((1,15,5,7),32), "successful lift")
    print("repeatable pivot fails mod 16 while exact lift succeeds mod 32")


def prescribed_lift_test():
    m, x, b = 64, 13, (1,3,5,29)
    need(modular_independent((x, *b),m), "projected five-basis")
    rows = []
    for e in product((-1,0,1), repeat=len(b)):
        total = 2*x + sum(u*y for u,y in zip(e,b))
        if total % m == 0:
            rows.append((tuple(u % 2 for u in e), (total//m) % 2))
    for h in (0,1):
        need(((1,1,1,1),h) in rows, f"conflicting row with parity {h}")
    for bits in product((0,1), repeat=len(b)):
        lifted = (x, x+m, *(v + m*u for v,u in zip(b,bits)))
        need(not modular_independent(lifted,2*m), f"unexpected lift {lifted}")
    print("projected five-basis fails all 16 lifts at pivot 13 modulo 128")


def main():
    if "--self-test" in sys.argv:
        for mode, code, marker in [("--plant",10,"VIOLATION:"), ("--control",0,"CONTROL_OK")]:
            res = subprocess.run([sys.executable,__file__,mode], capture_output=True, text=True)
            need(res.returncode == code and marker in res.stdout, f"self-test {mode}")
            print(res.stdout.strip())
        return
    if "--plant" in sys.argv or "--control" in sys.argv:
        a = (1,3,5,7,9,21)
        c = (1,3,5,21)
        need(matrix_rank(rows(a,c)) == (6 if "--plant" in sys.argv else 5), "wrong endpoint rank")
        print("CONTROL_OK")
        return
    r, x, y = endpoint_test()
    count = split_test()
    lift_test()
    prescribed_lift_test()
    path = Path(__file__)
    manifest = dict(script=path.name, script_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                    constants=dict(rank=str(r), swap=f"{x} to {y}", nodes=str(count)))
    path.with_name("constants.json").write_text(json.dumps(manifest,indent=2)+"\n")


if __name__ == "__main__":
    main()
