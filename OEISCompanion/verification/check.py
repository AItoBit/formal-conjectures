"""Check the ten source digests and three Lean axiom reports from the repository root."""
import hashlib
import json
import re
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
logs = Path(sys.argv[1]) if len(sys.argv) > 1 else here
manifest = json.loads((here / "declarations.json").read_text())
allowed = {"propext", "Classical.choice", "Quot.sound"}
changed = set(manifest["added"] + manifest["changed_tests"])
unresolved = set(manifest["open"])


def require(condition, label):
    if not condition:
        raise SystemExit(f"Verification failed for {label}")


def read_report(name):
    text = (logs / f"{name}.log").read_text()
    reports = {
        key: {s.strip() for s in values.split(",") if s.strip()}
        for key, values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    }
    for key in re.findall(r"'([^']+)' does not depend on any axioms", text):
        reports[key] = set()
    return reports


for item in manifest["modules"]:
    path = Path("FormalConjectures/OEIS") / item["file"]
    require(hashlib.sha256(path.read_bytes()).hexdigest() == item["edited_sha256"], path)
    require(path.read_text().count("sorry") == len(item["targets"]), path)
audit = read_report("Audit")
require(set(audit) == changed | unresolved, "repository declaration names")
for key in changed:
    require(audit[key] <= allowed, key)
for key in unresolved:
    require("sorryAx" in audit[key], key)
print(f"Checked {len(changed)} contributions and identified {len(unresolved)} unresolved targets.")
for name in ("OEISProofs", "HaslerSieve"):
    source = (here.parent / f"{name}.lean").read_text()
    require(not re.search(r"\b(sorry|admit|unsafe|axiom|native_decide|sorryAx)\b|\+native", source), name)
    results = read_report(name)
    require(len(results) == source.count("#print axioms "), name)
    if name == "OEISProofs":
        require(changed <= set(results), name)
    for key, values in results.items():
        require(values <= allowed, key)
    print(f"Verified {len(results)} axiom reports in {name}.")
