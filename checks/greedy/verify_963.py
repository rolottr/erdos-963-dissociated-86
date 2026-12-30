"""Reproduce the finite tables, exact branch certificates and test the parity argument."""
import argparse
import hashlib
import json
from itertools import combinations, product
from math import comb, factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
TREES = [(5, 21), (6, 36), (7, 67), (8, 130)]
FILES = {
    "cuts": "59e4bb13e2ea0109cdfc45c7d0efef744288967e035049930b7b9d1f566316e8",
    "families": "c8283c9ae10d445086d0569cc693a320b142a3de7aec463bed36175bfe3ecc24",
}
FAULTS = ("edge", "truncated", "outside", "repeat", "family", "cap", "cofactor", "parity")


class Violation(ValueError):
    pass


def need(ok, reason):
    if not ok:
        raise Violation(reason)


def load(name):
    data = (HERE / (name + ".jsonl")).read_bytes()
    need(hashlib.sha256(data).hexdigest() == FILES[name], name + " digest")
    return [json.loads(row) for row in data.splitlines()]


def dissociated(a):
    sums = {sum(b) for j in range(len(a)+1) for b in combinations(a, j)}
    return len(sums) == 1 << len(a)


def replay(trees):
    need([(k, n) for k, n, _, _ in trees] == TREES, "tree specification")
    total = 0
    for k, n, hit, cuts in trees:
        need(not hit, "unexpected unverified survivor")
        pending = [frozenset(range(1, n+1))]
        for edge in cuts:
            need(bool(pending), "trailing node")
            pool = pending.pop()
            need(len(edge) == len(set(edge)) == k, "wrong edge size")
            need(pool.issuperset(edge), "cut uses deleted or absent point")
            need(dissociated(edge), "colliding sums on cut")
            if len(pool) > 2**(k-1):
                pending.extend(pool - {x} for x in reversed(edge))
        need(not pending, "unclosed branch")
        total += len(cuts)
    return total


def term(label, k, i):
    p = 1031
    if label == "binary":
        return (1 << i) + i % 3
    if label == "shift":
        return i+1 + (1 << ((i+1).bit_length()-1))
    if label == "box":
        return 1 + sum((k+2)**j for j in range(k) if i & (1 << (k-1-j)))
    if label == "sidon":
        return i * 2*p + pow(i, 2, p) + 1
    if label == "B3":
        return i + pow(i, 2, p)*3093 + pow(i, 3, p)*3093**2 + 1
    raise Violation("unknown family")


def family_check(rows):
    expected = set(product(range(6, 11), ("binary", "shift", "box", "sidon", "B3")))
    for k, label, indices in rows:
        need((k, label) in expected, "wrong family or duplicate test")
        expected.remove((k, label))
        a = [term(label, k, i) for i in range(2**k)]
        need(len(set(a)) == 2**k and min(a) > 0, "family size or sign")
        need(len(indices) == k+1 and all(0 <= i < len(a) for i in indices), "bad witness size")
        need(dissociated([a[i] for i in indices]), "dependent family witness")
    need(not expected, "missing family")
    return len(rows)


def support_cap(s):
    r = (s-1)//2
    arcs = [{(start+i) % s for i in range(r)} for start in range(s)]
    for selected in combinations(arcs, r+1):
        need(any(a.isdisjoint(b) for a,b in combinations(selected, 2)), "cyclic bound")
    for j in range(r):
        need(s-j >= j+1, "upper shadow degree")
    return comb(s-1, r-1)


def tables(claim, det_bound):
    weights = {s: support_cap(s) for s in (3,5,7)}
    odd = [d + sum(comb(d,s)*w for s,w in weights.items() if s<=d) for d in range(1,8)]
    need(odd == claim, "incorrect odd upper bounds")
    totals = [sum(odd[:d]) for d in range(1,8)]
    need(all(t < 2**(d+1) for d,t in enumerate(totals, 1)), "positive threshold")
    need(all(t < 2**d for d,t in enumerate(totals[:4], 1)), "signed threshold")
    need(totals[-1] == 225, "shell sum")
    for c, first in ((1,5),(2,7)):
        need(next(d for d,x in enumerate(odd,1) if x>c*2**(d-1)) == first, "first gap")
    bounds = {}
    for h in (5,7):
        n = h-1
        limit = isqrt(n**n * (factorial(h+1)//2)**2)
        need(limit == det_bound[h], "cofactor bound")
        bounds["D"+str(h)] = str(limit)
    return dict(bounds, RANK7=str(totals[-1]), ODD7=str(odd[-1]))


def gf2(rows):
    pivots = {}
    for word in rows:
        while word:
            i = word.bit_length()
            if i not in pivots:
                pivots[i] = word
                break
            word ^= pivots[i]
    return len(pivots)


def parity_trials(height):
    cases = 0
    for h in range(2, 5):
        for basis in combinations(range(1, 18, 2), h):
            if not dissociated(basis):
                continue
            rows = set()
            for word in product(range(-height, height+1), repeat=h):
                if sum(x*y for x,y in zip(word, basis)) == 0:
                    rows.add(sum((x % 2) << j for j,x in enumerate(word)))
            need(gf2(rows) <= h-1 and all(bin(w).count("1") % 2 == 0 for w in rows),
                 "invalid parity projection")
            if basis == (1, 3):
                need(gf2(rows) == 1, "lost necessary parity row (3,-1)")
            cases += 1
    return cases


def verify(fault=None):
    trees = load("cuts")
    families = load("families")
    cap = [1,2,4,8,19,50,141]
    det = {5:5760, 7:4354560}
    if fault == "edge":
        trees[0][3][0] = [1,2,3,4,5]
    elif fault == "truncated":
        trees[0][3].pop()
    elif fault == "outside":
        trees[0][3][1] = trees[0][3][0]
    elif fault == "repeat":
        trees[0][3][0][1] = trees[0][3][0][0]
    elif fault == "family":
        families[0][2][0] = families[0][2][1]
    elif fault == "cap":
        cap[-1] -= 1
    elif fault == "cofactor":
        det[5] -= 1
    constants = tables(cap, det)
    constants["CUTS"] = str(replay(trees))
    constants["FAMILIES"] = str(family_check(families))
    constants["PARITY"] = str(parity_trials(2 if fault == "parity" else 3))
    return constants


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", nargs="?", const="all", choices=("all","control")+FAULTS)
    parser.add_argument("--write-constants", action="store_true")
    args = parser.parse_args()
    if args.self_test and args.self_test != "control":
        for fault in FAULTS if args.self_test == "all" else (args.self_test,):
            try:
                verify(fault)
            except Violation as exc:
                print("VIOLATION:", fault, exc)
            else:
                print("Undetected fault", fault)
                return 1
        return 10
    try:
        constants = verify()
        script = Path(__file__)
        manifest = {"script": script.name, "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
                    "constants": constants}
        if args.write_constants:
            (HERE / "constants.json").write_text(json.dumps(manifest, indent=2, sort_keys=True)+"\n")
        else:
            need(json.loads((HERE / "constants.json").read_text()) == manifest, "manifest drift")
    except Violation as exc:
        print("VIOLATION:", exc)
        return 10
    print(json.dumps(constants, sort_keys=True))
    for k in sorted(FILES):
        print(k, FILES[k])
    print("CONTROL_OK" if args.self_test else "FINITE_CHECKS_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
