"""Integer elimination for the odd rank-four case of #963(ii)."""
from functools import lru_cache, reduce
import hashlib
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import subprocess
import sys
import tempfile


def need(ok, what):
    if not ok:
        print("VIOLATION:", what)
        raise SystemExit(10)


def independent(b):
    s = 1
    for x in b:
        if s & (s << x):
            return False
        s |= s << x
    return True


def avoid(a, k):
    need(not any(independent(b) for b in combinations(a,k)), f"independent {k}-subset")


def constraints():
    # On a sorted five-subset of odds, only c+b+a=d or c+b-a=d can occur.
    for indices in combinations(range(8),5):
        alternatives = []
        for a,b,c,d in combinations(indices,4):
            for sign in (1,-1):
                row = [0]*8
                row[a],row[b],row[c],row[d] = sign,1,1,-1
                alternatives.append(tuple(sum(row[j:]) for j in range(8)))
        yield tuple(alternatives)


def primitive(row):
    factor = reduce(gcd, row)
    return tuple(x//factor for x in row) if factor > 1 else row


def impossible(r):
    return r[0] % 2 == 1 or min(r) > -1 or max(r) < 1


@lru_cache(maxsize=32768)
def clear(row, pivot, eq):
    if not row[pivot]:
        return row
    return primitive(tuple(eq[pivot]*x-row[pivot]*y for x,y in zip(row,eq)))


def branch(groups, chosen, basis=()):
    # Earlier alternatives have already been reduced against the current basis.
    pivot = next(i for i in (1,2,3,4,5,6,7,0) if chosen[i])
    reduced = tuple(clear(r,pivot,chosen) for r in basis)
    for i,r in enumerate(reduced):
        need(any(r), "lost basis rank")
        if impossible(r):
            return 1
        for other in (*reduced[:i], chosen):
            for sign in (1,-1):
                pair = primitive(tuple(x+sign*y for x,y in zip(r,other)))
                need(any(pair), "dependent rows")
                if impossible(pair):
                    return 1
    best, pending = None, []
    for group in groups:
        options = []
        for row in group:
            r = clear(row,pivot,chosen)
            if not any(r):
                break
            if not impossible(r):
                options.append(r)
        else:
            if not options:
                return 1
            pending.append(options)
            if best is None or len(options) < len(best):
                best = options
    need(best is not None, f"unresolved integer system {basis} {chosen}")
    return 1 + sum(branch(pending,r,reduced+(chosen,)) for r in best)


def prefix_check():
    b = (1,7,11,13,15)
    tail = (17,19,21,25,29,31,35)
    need(independent(b) and max(b)<min(tail), "ordered witness")
    avoid(b+tail,6)
    source = Path(__file__).with_name("prefix.cpp")
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    need(digest == "e5812a4b201bf341bf89eb075b9db12f7771283c356d080c297ad80e1b04fbcf", "prefix checker digest")
    with tempfile.TemporaryDirectory() as work:
        exe = str(Path(work) / "prefix")
        subprocess.run(["c++","-std=c++17","-O3",str(source),"-o",exe],check=True)
        result = subprocess.run([exe], capture_output=True, text=True)
        need(result.returncode == 0, "counterexample or failed precondition in tail search")
        count = int(result.stdout.strip())
    direct = sum(independent(b) for b in combinations(range(1,42,2),5))
    need(count == direct, "inconsistent prefix count")
    print(f"all {count} bases up to 41 admit at most {len(tail)} larger odds without rank six")
    return count


def main():
    if "--self-test" in sys.argv:
        for mode, code, marker in [("--plant",10,"VIOLATION:"), ("--control",0,"CONTROL_OK")]:
            result = subprocess.run([sys.executable,__file__,mode], capture_output=True, text=True)
            need(result.returncode == code and marker in result.stdout, f"self-test {mode}")
            print(result.stdout.strip())
        return
    witness = tuple(range(1,14,2))
    if "--plant" in sys.argv or "--control" in sys.argv:
        avoid(witness+((15,) if "--plant" in sys.argv else ()),5)
        print("CONTROL_OK")
        return
    avoid(witness,5)
    need(any(independent(b) for b in combinations(witness,4)), "missing lower witness")
    groups = list(constraints())
    need(len(groups)==56 and all(len(g)==10 for g in groups), "clash counts")
    nodes = 1 + sum(branch(groups,r) for r in groups[0])
    print(f"odd maximum at rank 4 is {len(witness)}, exclusion nodes {nodes}")
    # Separate valid examples of a one-point deletion followed by a split.
    for a,b,extra,d in [
        ((1,3,5,7,9,11,13,15,17,19,21,23,27,29), (25,31,33,37,39,45,49,51,55,57), 35,6),
        (tuple(range(1,44,2)),tuple(range(47,90,2)),45,7),
    ]:
        avoid(a,d)
        avoid(b,d)
        need(len(set(a+b+(extra,)))==len(a)+len(b)+1, "overlap")
        print(f"split certificate for {len(a)+len(b)+1} labels by deleting {extra}, classes avoid {d}")
    bases = prefix_check()
    path = Path(__file__)
    manifest = dict(script=path.name, script_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                    constants=dict(maximum=str(len(witness)), nodes=str(nodes), bases=str(bases)))
    path.with_name("constants.json").write_text(json.dumps(manifest,indent=2)+"\n")


if __name__ == "__main__":
    main()
