"""Recompute the finite certificates, receipts, controls and both legacy searches."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(args, expected=0):
    proc = subprocess.run(args, stdout=subprocess.PIPE)
    print(proc.stdout.decode(), end="", flush=True)
    require(proc.returncode == expected, f"{args} returned {proc.returncode}, expected {expected}")
    return proc.stdout


def replay(folder, work):
    receipt = json.loads((folder / "gate0_receipt.json").read_bytes())
    source = folder / receipt["script"]
    require(receipt["status"] == "pass" and receipt["exit_code"] == 0
            and not receipt.get("timed_out"), f"failed receipt for {folder}")
    require(digest(source.read_bytes()) == receipt["script_sha256"], f"source drift in {folder}")
    print(f"\nChecking {source}", flush=True)
    cmd = [sys.executable, source]
    args = []
    if folder != Path("."):
        copy = shutil.copytree(folder, work / folder.name)
        cmd = [sys.executable, copy / source.name]
        manifest = copy / "constants.json"
        manifest.unlink()
        if folder.name == "greedy":
            args = ["--write-constants"]
        if folder.name == "scaling":
            args = ["--write-constants", manifest]
    output = run(cmd + args)
    require(len(output) == receipt["stdout_bytes"] and digest(output) == receipt["stdout_sha256"],
            f"output drift in {folder}")
    if folder != Path("."):
        require(manifest.read_bytes() == (folder / manifest.name).read_bytes(),
                f"constant drift in {folder}")
        data = json.loads(manifest.read_bytes())
        values = data.get("constants", data)
        doc = (folder / "proof.md").read_text()
        for key, value in values.items():
            if key not in {"script", "script_sha256"}:
                tag = f"<!-- const:{key} -->{value}<!-- /const -->"
                require(tag in doc, f"missing or incorrect {key} in {folder}")
    if folder.name == "greedy":
        faults = run(cmd + ["--self-test"], 10)
        require(faults.count(b"VIOLATION:") == 8, "missing greedy fault")
        control = run(cmd + ["--self-test", "control"])
    else:
        control = run(cmd + ["--self-test"])
        require(b"VIOLATION:" in control, f"missing fault detection in {folder}")
    require(b"CONTROL_OK" in control, f"missing positive control in {folder}")


def engine(letter, work):
    program = work / letter
    run(["g++", "-std=c++20", "-O3", "-march=native", "-pthread",
         f"engine_{letter.lower()}.cpp", "-o", program])
    lines = run([program]).decode().splitlines()
    s = set(json.loads(Path("results.json").read_bytes())["new_record"]["positive_set"])
    cases = [
        ("S86_new_record", 86, None),
        ("S86_plus_80_neg", 87, s | {80}),
        ("S86_plus_84_neg", 87, s | {84}),
        ("backlands85", 85, None),
        ("interval_1_83", 83, None),
        ("interval_1_84_neg", 84, set(range(1, 85))),
    ]
    require(len(lines) == len(cases), "incomplete legacy search")
    for line, (label, size, ambient) in zip(lines, cases):
        expected = [letter, label, f"|S|={size}", "k=8", f"has_k={int(ambient is not None)}"]
        require(line.split()[:5] == expected, f"unexpected search result: {line}")
        if ambient:
            witness = json.loads(line.split("wit=")[1])
            sums = {0}
            for x in witness:
                sums |= {v + x for v in sums}
            require(len(witness) == 8 and set(witness) <= ambient and len(sums) == 256,
                    f"invalid control: {line}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        replay(Path("."), root)
        folders = sorted(p for p in Path("checks").iterdir() if p.is_dir() and not p.name.startswith("_"))
        require(len(folders) == 9, "incomplete certificate set")
        for folder in folders:
            replay(folder, root)
        for name in "AB":
            engine(name, root)
