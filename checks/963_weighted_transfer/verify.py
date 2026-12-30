"""Exact arithmetic checks for the weighted transfer to large d in #963(ii)."""
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from pathlib import Path
import subprocess
import sys


def need(ok, what):
    if not ok:
        print("VIOLATION:", what)
        raise SystemExit(10)


def parameters(k, multiplier):
    t = 2*k+6
    D = multiplier * (k+1) * (t+1)
    margin = 2**(k-1) - t - D**3
    need(margin >= 0, f"cube budget K={k} D={D} slack={margin}")
    return t, D, margin


def thresholds():
    k = 61
    multiplier = 130
    t, D, slack = parameters(k, multiplier)
    print(f"K={k} t={t} D={D} slack={slack} fraction={float(F(slack,2**(k-1))):.8f}")
    # Each linear factor grows by at most 63/62 at each step from K=61.
    need(F(k+2,k+1)**6 < 2 and F(t+3,t+1) <= F(k+2,k+1), "induction ratio")
    for j in (*range(k, 90), 100, 160, 500, 1000, 10000):
        u, y, _ = parameters(j, multiplier)
        need((j+2)*62 <= (j+1)*63 and (u+3)*62 <= (u+1)*63, "growth")
        for h in (2**(j-1)+1, 2**j-1, 2**j):
            need((h-1).bit_length() == j, "upper logarithm")
            need(h-u >= y**3 and 8*(h-u) <= 2**(u//2), "size constraints")
    root_bound = F(99,70)
    need(root_bound**2 > 2, "square root upper bound")
    # pi < 22/7 by the positive integral of x^4(1-x)^4/(1+x^2) on [0,1].
    factor = F(22,7)**2 / 8 * (2+root_bound+F(1,8))**2
    need(factor < 16, "price factor")
    u = F(2*16,multiplier)
    need(u < F(1,4), "contraction")
    burn = 0
    while 2*u + (2-u)/2**burn >= F(1,2):
        burn += 1
    d0 = 2**(k-1)+burn
    print(f"factor={factor} ~ {float(factor):.8f} gap={float(16-factor):.8f}")
    print(f"upper={u} ~ {float(u):.8f} final={2*u+(2-u)/2**burn} ~ {float(2*u+(2-u)/2**burn):.8f}")
    return dict(multiplier=multiplier, K=k, factor=str(factor), U=str(u), burn=burn, d0=d0)


def certificate_barrier(last):
    # Bound (sum sqrt(L_i))^2 from below after normalizing by Q 2^t.
    worst = None
    for k in range(1, last+1):
        sqrt_h_upper = F(2**(k//2)) * (F(99,70) if k % 2 else 1)
        for t in range(1, min(2**k, 101)):
            if t == 100:
                # Single bound for all t >= 100.
                weight_lower = F(3)
            else:
                root_lower = F(2**(t//2)) * (F(7,5) if t % 2 else 1)
                root_upper = F(2**(t//2)) * (F(99,70) if t % 2 else 1)
                r_lower = max(1, 2**(k-1)+1-t)
                weight_lower = F(17,5)*(1-1/root_lower) + r_lower/root_upper
            ratio = F(9,8)*(k+1)*(t+1)*weight_lower**2/sqrt_h_upper
            need(ratio > 1, f"certificate lower bound K={k} t={t}")
            if worst is None or ratio < worst[0]:
                worst = ratio, k, t
    ratio, k, t = worst
    print(f"barrier up to K={last}, least ratio={ratio} ~ {float(ratio):.8f} at K={k} t={t}")
    return last


def cells():
    for k in (1, 2, 6, 61, 160):
        for w in (F(1), F(99,100), F(1,2), F(1,5), F(1,11), F(1,53)):
            # Exponential cell cover. Endpoints of the geometric cells belong to just one cell.
            count = -(-k // w)
            need((1+w)**count >= 2**k and count*w <= k+1, "cell cover")
            for L in (2, 10, 2**k):
                for spectrum in ((1,), (1, 1, 1), (2, 7, 31), (1, 2**(k+3))):
                    sizes = spectrum[:count]
                    n = sum(sizes)
                    actual = sum(F(m,n)/(1+2*w*m/L) for m in sizes)
                    need(actual <= 1/(1+2*w*w*n/(L*(k+1))), "averaged miss estimate")
    print("cell and averaged miss probes K=1,2,6,61,160")


def affine_probe():
    # Finite-grid analogue of phase pairing, with prime grid sizes and distinct labels.
    for p in (7, 17, 41):
        for labels in ((0, 1), tuple(range(p)), (1, 3, 5)):
            for radius in (0, 1, p//3):
                size = 2*radius+1
                counts = [sum(min(z, p-z) <= radius for z in ((a*x+b) % p for x in labels))
                          for a, b in product(range(p), repeat=2)]
                density = F(size,p)
                mean = len(labels)*density
                need(F(sum(counts),p*p) == mean, "mean")
                variance = F(sum(z*z for z in counts),p*p)-mean**2
                need(variance == mean*(1-density), "pairwise independence")
                need(F(counts.count(0),p*p) <= 1/(1+mean), "miss")
    print("finite-grid affine probes p=7,17,41")


def code_probe():
    for r in range(2, 6):
        q = 2**(r-1)
        codes = [0]+[2**i for i in range(r-1)]
        for t in (1,2,3):
            Q = (t+1)*q
            reps = [Q*2**i for i in range(t)] + [(t+1)*x+1 for x in codes]
            for word in product((-1,0,1), repeat=t+r):
                if not any(word) or sum(word):
                    continue
                need(sum(a*b for a,b in zip(word,reps)) % (Q*2**t) != 0, "combined code")
    print("all balanced ternary words for model codes r=2..5 and t=1..3")


def self_test():
    for case, code, message in [("--plant",10,"VIOLATION:"),("--control",0,"CONTROL_OK")]:
        result = subprocess.run([sys.executable,__file__,case],text=True,capture_output=True)
        need(result.returncode == code and message in result.stdout, "calibration "+case)
        print(result.stdout.strip())


def main():
    if "--self-test" in sys.argv:
        self_test()
        return
    if "--plant" in sys.argv or "--control" in sys.argv:
        parameters(61, 132 if "--plant" in sys.argv else 130)
        print("CONTROL_OK")
        return
    constants = thresholds()
    constants["barrier"] = certificate_barrier(29)
    cells()
    affine_probe()
    code_probe()
    path = Path(__file__)
    manifest = {"script":path.name,"script_sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
                "constants":{k:str(v) for k,v in constants.items()}}
    path.with_name("constants.json").write_text(json.dumps(manifest, indent=2)+"\n")
    print(f"d0={constants['d0']}")


if __name__ == "__main__":
    main()
