"""Run from a clean checkout with Lean 4.36.0, Lake and Python 3.9+."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)


def run(*args):
    print("$", *args)
    proc = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding="utf-8", errors="replace")
    print(proc.stdout, end="")
    print(f"[exit {proc.returncode}]")
    proc.check_returncode()
    return proc.stdout


def require(value, msg):
    if not value:
        raise SystemExit(msg)


files = [Path("TwoSwaps.lean"), *sorted(Path("TwoSwaps").glob("*.lean"))]
audit = Path("Audit.lean")
control = [Path(s) for s in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py")]
print("SHA-256 (UTF-8, LF newlines)")
for path in files + [audit] + control:
    src = path.read_text(encoding="utf-8")
    print(hashlib.sha256(src.encode("utf-8")).hexdigest(), path.as_posix())

deny = re.compile(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat|"
                  r"implemented_by|extern|partial|run_tac|run_elab|elab|macro)\b|#eval|#reduce|"
                  r"set_option\s+(debug|compiler|trust)")
decls = set()
for path in files + [audit]:
    src = path.read_text(encoding="utf-8")
    require(not deny.search(src), f"Review disallowed text in {path}")
    for name in re.findall(r"^(?:theorem|def|abbrev) ([\w.]+)", src, re.M):
        decls.add("TwoSwaps." + name)
requested = re.findall(r"^#print axioms ([\w.]+)", audit.read_text(encoding="utf-8"), re.M)
require(decls == set(requested) and len(requested) == len(decls), "Audit coverage mismatch")
print(f"Source screen passed. {len(decls)} named declarations scheduled for audit.")
version = run("lean", "--version")
require("version 4.36.0," in version, "Expected Lean 4.36.0")
run("lake", "--version")
run("lake", "build")
out = run("lake", "env", "lean", "Audit.lean")
used, seen = set(), set()
for line in out.splitlines():
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
    require(m, "Unexpected audit line: " + line)
    seen.add(m.group(1))
    if m.group(2):
        used.update(a.strip() for a in m.group(2).split(","))
require(seen == decls, "Not every declaration was audited")
require(used <= {"propext", "Classical.choice", "Quot.sound"}, f"Unexpected axiom in {used}")
print("Observed axiom union:", ", ".join(sorted(used)))
run("lake", "env", "leanchecker", "--fresh", "-v", "TwoSwaps")
print("PASS: Lean build, declaration audit and fresh kernel replay.")
