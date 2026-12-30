"""Verify an obstruction to deleting one point before two-color induction."""
import hashlib
from pathlib import Path
import json
import subprocess
import sys
import tempfile


def need(ok, what):
    if not ok:
        print("VIOLATION:", what)
        raise SystemExit(10)


def contains(a, k, i=0, sums=1):
    for j in range(i,len(a)+1-k):
        shifted = sums << a[j]
        if not (shifted & sums) and (k==1 or contains(a,k-1,j+1,sums|shifted)):
            return True
    return False


def main():
    if "--self-test" in sys.argv:
        for mode, code, marker in [("--plant",10,"VIOLATION:"), ("--control",0,"CONTROL_OK")]:
            result = subprocess.run([sys.executable,__file__,mode], capture_output=True, text=True)
            need(result.returncode == code and marker in result.stdout, f"self-test {mode}")
            print(result.stdout.strip())
        return
    a = (107,105,*range(89,0,-2))
    if "--plant" in sys.argv or "--control" in sys.argv:
        # A proposed rank-six color class with one extra point in the bad run.
        red = tuple(range(45 if "--plant" in sys.argv else 47,90,2))
        need(not contains(red,7), "monochromatic seven")
        print("CONTROL_OK")
        return
    need(contains(a,7), "missing seven")
    need(not contains(a[2:24],7) and not contains(a[24:],7), "two-deletion control")
    print("rank seven, two deletions suffice")
    path = Path(__file__)
    cpp = path.with_name("split.cpp")
    digest = hashlib.sha256(cpp.read_bytes()).hexdigest()
    need(digest == "4fe8086725070c1e29dd0ee362b372c17c0d251acd055f32c0174a3fd9cc6ecb", "source digest")
    with tempfile.TemporaryDirectory() as work:
        program = str(Path(work) / "split")
        subprocess.run(["c++","-std=c++17","-O3",str(cpp),"-o",program], check=True)
        result = subprocess.run([program], capture_output=True, text=True)
        need(result.returncode == 0, f"split checker returned {result.returncode}")
        edges, calls = map(int,result.stdout.split())
    need(edges==775247 and calls>0, "enumeration totals")
    print(f"no one-deletion split, {edges} edges and {calls} completion states")
    manifest = dict(script=path.name, script_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                    constants=dict(size=str(len(a)), edges=str(edges), calls=str(calls)))
    path.with_name("constants.json").write_text(json.dumps(manifest,indent=2)+"\n")


if __name__ == "__main__":
    main()
