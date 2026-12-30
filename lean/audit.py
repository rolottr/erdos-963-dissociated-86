"""Audit the entire exported theorem list from both local modules."""
from pathlib import Path
import re
import subprocess
import tempfile

names = []
for module in ("Selection963", "Bridge963"):
    text = Path(module + ".lean").read_text()
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", text):
        raise SystemExit(f"forbidden proof shortcut in {module}")
    names.extend("Campaign963." + name for name in
                 re.findall(r"^theorem (?:Campaign963\.)?(\w+)", text, re.M))
if len(set(names)) != 29 or len(names) != 29:
    raise SystemExit("unexpected public theorem list")

with tempfile.TemporaryDirectory() as work:
    query = Path(work) / "Audit.lean"
    query.write_text(
        "import Bridge963\n\n/-! Axiom dependencies of the public theorems for Erdős 963. -/\n\n"
        + "".join("#print axioms " + n + "\n" for n in names)
    )
    output = subprocess.check_output(["lake", "env", "lean", str(query)], text=True)
print(output, end="")
standard = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    prefix = "'" + name + "' "
    if prefix + "does not depend on any axioms" in output:
        continue
    hits = re.findall(re.escape(prefix) + r"depends on axioms:\s*\[([^\]]*)\]", output)
    if len(hits) != 1 or not {a.strip() for a in hits[0].split(",")} <= standard:
        raise SystemExit(f"unexpected or missing axiom report for {name}")
print(f"Verified the axioms of {len(names)} public theorems")
