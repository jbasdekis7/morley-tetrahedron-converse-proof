#!/usr/bin/env python3
"""Reproduce the verification of Tran's Conjecture 8.5 (regular Morley tetrahedra) from this repository.

    python verify.py            exact-integer replays, symbolic and rational checks, file manifest
    python verify.py --lean     additionally the strict Lean 4.33.1 build with its axiom audit

Steps (each must pass):

  manifest     every file matches SHA256SUMS.txt
  secant       the secant cover, replayed over the whole domain by two integer engines
  hybrid       the 143,698-node certificate, replayed twice
  symbolic     polynomial identities behind the argument (needs SymPy)
  rational     rational and 160-bit tests of the interval engine
  probes       rational probes of four screens of the engine
  lean         (optional) strict build of lean/, exact-type checks, axiom audit

A C compiler (clang or gcc, 64-bit) is needed for the integer engines; see verifiers/toolchain.py.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run verify.py with Python assertions enabled (no -O)")

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "SHA256SUMS.txt"
SKIP_DIRS = {".git", ".build", ".lake", "__pycache__", "results"}


def tracked_files():
    out = []
    for path in sorted(ROOT.rglob("*")):
        rel = path.relative_to(ROOT)
        if path.is_file() and not (set(rel.parts) & SKIP_DIRS) and rel.name != MANIFEST.name \
                and path.suffix not in (".pyc", ".olean", ".ilean"):
            out.append(rel)
    return out


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_manifest():
    lines = ["%s  %s" % (sha256(ROOT / rel), rel.as_posix()) for rel in tracked_files()]
    MANIFEST.write_bytes(("\n".join(lines) + "\n").encode("utf8"))
    print("wrote %s (%d files)" % (MANIFEST.name, len(lines)))


def step_manifest():
    listed = {}
    for line in MANIFEST.read_text(encoding="utf8").splitlines():
        digest, name = line.split("  ", 1)
        listed[name] = digest
    present = {rel.as_posix() for rel in tracked_files()}
    missing = sorted(set(listed) - present)
    extra = sorted(present - set(listed))
    changed = sorted(n for n in present & set(listed) if sha256(ROOT / n) != listed[n])
    assert not missing, "files missing: %s" % missing[:5]
    assert not extra, "files not in the manifest: %s" % extra[:5]
    assert not changed, "files changed: %s" % changed[:5]
    return "%d files match" % len(listed)


def run_script(script, *args):
    """Run one checker in its own interpreter and return the JSON it writes."""
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "result.json"
        cmd = [sys.executable, "-B", "-X", "utf8", str(ROOT / script), *args, "--json", str(out)]
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf8", errors="replace",
                              env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
        if proc.returncode != 0 or not out.is_file():
            tail = (proc.stdout + proc.stderr).strip().splitlines()[-12:]
            raise AssertionError("%s failed (exit %s)\n%s" % (script, proc.returncode, "\n".join(tail)))
        return json.loads(out.read_text(encoding="utf8"))


def step_secant(args):
    extra = ["--jobs", str(args.jobs)] if args.jobs else []
    r = run_script("verifiers/secant/replay.py", *extra)
    assert r["coarse_cells"] == 12496 and r["unresolved_leaves"] == 0 and r["budget_leaves"] == 0
    assert r["leaves"] * 2 == r["nodes"] + r["adaptive_cells"]
    assert r["matches_reference_receipt"]
    return ("%d cells, %d nodes, %d leaves, 0 unresolved, %d reflection exits, %d compact-face exits; "
            "largest endpoint %d < 2^63" % (r["coarse_cells"], r["nodes"], r["leaves"], r["reflection_exits"],
                                           r["compact_face_exits"], r["max_box_endpoint"]))


def step_hybrid(args):
    results = run_script("verifiers/hybrid/replay.py", "--kind", "both")
    assert [r["verifier"] for r in results] == ["guided", "rectangles"]
    for r in results:
        assert r["roots"] == 12496 and r["nodes"] == 143698 and r["tallies"]["leaves"] == 78097
        assert r["streams_consumed"] == 3
    assert results[0]["tallies"] == results[1]["tallies"] and results[0]["sha256"] == results[1]["sha256"]
    return "143698 nodes, 78097 leaves accepted by both replays (%.0f s and %.0f s)" % (
        results[0]["seconds"], results[1]["seconds"])


def step_symbolic(args):
    try:
        import sympy  # noqa: F401
    except ImportError:
        raise AssertionError("SymPy is not installed: pip install -r requirements.txt") from None
    r = run_script("verifiers/checks/symbolic_identities.py")
    return "%d polynomial identities (SymPy %s)" % (r["total"], r["sympy"])


def step_rational(args):
    r = run_script("verifiers/checks/rational_checks.py")
    return "%d primitive checks, %d row enclosures, %d system enclosures, %d secant difference checks" % (
        r["primitive_checks"], r["rows"]["fully_enclosed"], r["systems"]["full_containment"],
        r["systems"]["secant_difference_checks"])


def step_probes(args):
    r = run_script("verifiers/checks/predicate_probes.py")
    return "%d probes" % sum(r["tests"].values())


def step_lean(args):
    cmd = [sys.executable, "-B", "-X", "utf8", str(ROOT / "lean" / "build.py")]
    if args.lean_path:
        cmd += ["--lean-path", args.lean_path]
    if args.skip_starts:
        cmd += ["--skip-starts"]
    proc = subprocess.run(cmd, cwd=ROOT / "lean")
    assert proc.returncode == 0, "Lean build failed"
    report = json.loads((ROOT / "lean" / ".build" / "report.json").read_text(encoding="utf8"))
    assert report["ok"] and report["axioms"]
    return "%d modules, %d axiom reports, all within [propext, Classical.choice, Quot.sound]" % (
        len(report["modules"]), len(report["axioms"]))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lean", action="store_true", help="also run the Lean build and axiom audit")
    ap.add_argument("--lean-path", default=os.environ.get("MORLEY_LEAN_PATH", ""),
                    help="directories with Mathlib's compiled modules (see lean/README.md)")
    ap.add_argument("--skip-starts", action="store_true",
                    help="with --lean: skip the kernel replay of the verified start cells (about 30 minutes)")
    ap.add_argument("--jobs", type=int, default=0, help="parallel processes for the secant replay")
    ap.add_argument("--only", nargs="+", metavar="STEP", help="run only these steps")
    ap.add_argument("--write-manifest", action="store_true", help="regenerate SHA256SUMS.txt and exit")
    args = ap.parse_args()
    if args.write_manifest:
        write_manifest()
        return
    steps = [("manifest", lambda a: step_manifest()), ("secant", step_secant), ("hybrid", step_hybrid),
             ("symbolic", step_symbolic), ("rational", step_rational), ("probes", step_probes)]
    if args.lean:
        steps.append(("lean", step_lean))
    if args.only:
        unknown = set(args.only) - {n for n, _ in steps} - {"lean"}
        assert not unknown, "unknown steps: %s" % sorted(unknown)
        if "lean" in args.only and not args.lean:
            steps.append(("lean", step_lean))
        steps = [s for s in steps if s[0] in args.only]
    print("Python %s on %s" % (sys.version.split()[0], sys.platform), flush=True)
    failed, started = [], time.perf_counter()
    for name, fn in steps:
        t = time.perf_counter()
        try:
            note = fn(args)
            print("[PASS] %-9s %6.1f s  %s" % (name, time.perf_counter() - t, note), flush=True)
        except Exception as error:  # report every step, then fail
            failed.append(name)
            print("[FAIL] %-9s %6.1f s  %s" % (name, time.perf_counter() - t, error), flush=True)
    print("-" * 78)
    if failed:
        sys.exit("FAILED: %s" % ", ".join(failed))
    print("ALL %d STEPS PASSED in %.1f s" % (len(steps), time.perf_counter() - started))


if __name__ == "__main__":
    main()
