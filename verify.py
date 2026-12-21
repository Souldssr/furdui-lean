"""Rebuild the archived proof and check the complete repository in a fresh directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "lean"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
COMPRESSED = "8257933cc4453d016aa31f63b2f3fa315d661816133b6509e20cd6b8059f34e9"
MODULES = """Reduction Series Obstruction Weights Classification Small Convergence
Euler LowWeights Hoffman Extension Family TupleSum ZetaBridge BasisBridge EndToEnd Statements""".split()
HOFFMAN = "OAI.NumberTheory.Transcendence.MixedTate.Hoffman."
UPSTREAM = {HOFFMAN + n for n in ("algebraicIndependent_pi_oddZeta", "hoffman_basis_rat", "hoffman_basis_alg")}
FINAL = UPSTREAM | {"HarmonicReduction.EndToEnd." + n for n in ("furdui", "outside", "joint_alg", "joint_rat")}
EXTRA = {"HarmonicReduction.Statements." + n for n in
         ("hasSum", "classification", "joint", "outside_alg", "transcendental")}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*cmd):
    """Run a tool without a shell. Preserve the full output, including warnings."""
    result = subprocess.run(cmd, cwd=SRC, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8", errors="replace")
    out = result.stdout
    print(out, end="", flush=True)
    check(result.returncode == 0, f"{cmd[0]} exited with {result.returncode}")
    check(not re.search(r"PANIC|uncaught exception|sorryAx|uses .sorry.", out), "Unexpected diagnostic")
    return out


def check_reports(log, expected):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    check(len(reports) == len(expected) and {n for n, _ in reports} == expected,
          "Missing, repeated or unexpected axiom report")
    for name, axioms in reports:
        check({a.strip() for a in axioms.split(",")} == AXIOMS, f"Unexpected axioms for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, required=True, help="Lean 4.34.1 bin directory")
    parser.add_argument("--mathlib", type=Path, required=True, help="built, pinned mathlib checkout")
    parser.add_argument("--export", type=Path, required=True, help="HoffmanBasis.solution.ndjson.zst")
    parser.add_argument("--work", type=Path, required=True, help="new scratch directory outside the repo")
    args = parser.parse_args()
    tools, lib, archive, work = (p.resolve() for p in (args.lean_bin, args.mathlib, args.export, args.work))
    check(not work.is_relative_to(ROOT) and not work.exists(), "Use a new directory outside the repository")
    check(archive.is_file(), "Missing proof export")
    with archive.open("rb") as f:
        digest = hashlib.sha256()
        for chunk in iter(lambda: f.read(4 << 20), b""):
            digest.update(chunk)
    check(digest.hexdigest() == COMPRESSED, "Unexpected compressed proof export")
    print("Verified compressed export SHA-256", COMPRESSED, flush=True)
    work.mkdir(parents=True)
    os.environ.update(TMP=str(work), TEMP=str(work), TMPDIR=str(work), PYTHONUTF8="1",
                      LEAN_NUM_THREADS="2", PATH=str(tools) + os.pathsep + os.environ["PATH"])
    ext = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + ext)
    version = run(lean, "--version")
    check("version 4.34.1," in version and LEAN in version, "Wrong Lean build")
    check(run("git", "-C", lib, "rev-parse", "HEAD").strip() == MATHLIB, "Wrong mathlib revision")
    manifest = json.loads((lib / "lake-manifest.json").read_text(encoding="utf-8"))
    search = [lib / ".lake/build/lib/lean"]
    for dep in manifest["packages"]:
        package = lib / manifest["packagesDir"] / dep["name"]
        print("Checking dependency", dep["name"])
        check(run("git", "-C", package, "rev-parse", "HEAD").strip() == dep["rev"],
              f"Wrong revision of {dep['name']}")
        search.append(package / ".lake/build/lib/lean")
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, search))
    c_file, replay = work / "Replay.c", work / ("Replay" + ext)
    names, binary = work / "mathlib-names.txt", work / "Hoffman.bin"
    print("Preparing the proof replay", flush=True)
    run(lean, "-DwarningAsError=true", "-j", "4", "-c", c_file, "replay/Replay.lean")
    run(tools / ("leanc" + ext), "-O2", "-o", replay, c_file)
    run(lean, "-s", "65536", "--run", "replay/Names.lean", names)
    run(sys.executable, "-B", "replay/pack.py", archive, names, binary)
    log = run(replay, binary, work / "CheckedHoffman.olean")
    check("Kernel checking 20661 declarations" in log and
          set(re.findall(r"^Checked (OAI\.\S+)$", log, re.M)) == UPSTREAM, "Unexpected replay targets")
    os.environ["LEAN_PATH"] = str(work) + os.pathsep + os.environ["LEAN_PATH"]
    for module in MODULES:
        print(f"Checking {module}.lean", flush=True)
        out = run(lean, "-DwarningAsError=true", "-j", "4", "-o", work / (module + ".olean"), module + ".lean")
        if module == "EndToEnd":
            check_reports(out, FINAL)
        if module == "Statements":
            check_reports(out, EXTRA)
    print(f"All {len(FINAL | EXTRA)} named axiom reports passed.", flush=True)
    modules = ["CheckedHoffman", *MODULES]
    log = run(tools / ("leanchecker" + ext), "-v", *modules)
    check(sorted(re.findall(r"^replaying (\S+)$", log, re.M)) == sorted(modules), "Missing module replay")
    print(f"Checked {len(modules)} modules. leanchecker exit code 0.")


if __name__ == "__main__":
    main()
