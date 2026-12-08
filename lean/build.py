#!/usr/bin/env python3
"""Strict build of the Lean sources, module by module, with timings and an axiom audit.

Mathlib must already be compiled. Either
  * run `lake exe cache get` in this directory first (the script then reads the Lake environment), or
  * pass --lean-path with the directories that hold Mathlib's compiled modules
    (the same list also works in the environment variable MORLEY_LEAN_PATH).
"""
import argparse, json, os, re, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / ".build"
STRICT = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

CORE = ["Physical", "Secant", "Dyadic", "Reflection", "Signs", "Orbit", "ReflectionTest", "Row", "Linear",
        "SecantBounds", "Divided", "Basic", "Frame", "BoxContract", "HullContract", "Joint", "JointFrame",
        "Leaves", "Keys", "Certificate", "RootKeys", "OrbitInventory", "Interface"]

def modules(with_starts):
    mods = [("OMAStatements.S_arxiv_2609_06553", False), ("OMAReductions.R_arxiv_2609_06553_R2", True),
            ("Audit.Arithmetic", True)]
    mods += [("MorleyTetrahedron." + m, True) for m in CORE]
    mods += [("Audit.Axioms", True)]
    if with_starts:
        parts = sorted(p.stem for p in (HERE / "MorleyTetrahedron" / "Starts").glob("Part*.lean"))
        mods += [("MorleyTetrahedron.Starts.Basic", True)]
        mods += [("MorleyTetrahedron.Starts." + p, True) for p in parts]
        mods += [("MorleyTetrahedron.Partial", True), ("Audit.Starts", True)]
    return mods

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lean-path", default=os.environ.get("MORLEY_LEAN_PATH", ""),
                    help="directories with Mathlib's compiled modules, separated like PATH")
    ap.add_argument("--skip-starts", action="store_true", help="skip the kernel replay of the verified start cells")
    ap.add_argument("--memory-mb", type=int, default=0, help="pass -M to lean")
    ap.add_argument("--force", action="store_true", help="rebuild modules that are already compiled")
    a = ap.parse_args()
    env = dict(os.environ)
    prefix = []
    if a.lean_path:
        env["LEAN_PATH"] = os.pathsep.join([str(OUT)] + [p for p in a.lean_path.split(os.pathsep) if p])
    elif (HERE / ".lake" / "packages").is_dir():
        probe = subprocess.run(["lake", "env", sys.executable, "-c", "import os;print(os.environ.get('LEAN_PATH',''))"],
                               cwd=HERE, capture_output=True, text=True)
        if probe.returncode != 0 or not probe.stdout.strip():
            sys.exit("Could not read the Lake environment: " + probe.stderr.strip())
        env["LEAN_PATH"] = os.pathsep.join([str(OUT), probe.stdout.strip()])
    else:
        sys.exit("Mathlib is not available: run `lake exe cache get` here, or pass --lean-path (see --help).")
    report, axioms, start, dirty = [], {}, time.perf_counter(), False
    for name, strict in modules(not a.skip_starts):
        src = HERE / (name.replace(".", "/") + ".lean")
        olean = OUT / (name.replace(".", "/") + ".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        fresh = olean.is_file() and olean.stat().st_mtime > src.stat().st_mtime
        if fresh and not dirty and not a.force and name not in ("Audit.Axioms", "Audit.Starts"):
            report.append(dict(module=name, seconds=0.0, cached=True)); continue
        dirty = dirty or name.startswith("MorleyTetrahedron.") or name.startswith("OMA")
        cmd = prefix + ["lean"] + (STRICT if strict else []) + (["-M%d" % a.memory_mb] if a.memory_mb else [])
        cmd += ["-R", str(HERE), "-o", str(olean), str(src)]
        t = time.perf_counter()
        p = subprocess.run(cmd, cwd=HERE, env=env, capture_output=True, text=True, encoding="utf8", errors="replace")
        sec = round(time.perf_counter() - t, 1)
        text = p.stdout + p.stderr
        if p.returncode != 0:
            print(text[-4000:]); sys.exit("FAILED: " + name)
        for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text):
            axioms[m.group(1)] = sorted(x.strip() for x in (m.group(2) or "").replace("\n", " ").split(",") if x.strip())
        report.append(dict(module=name, seconds=sec, cached=False))
        print("%-52s %8.1f s" % (name, sec), flush=True)
    bad = {k: v for k, v in axioms.items() if not set(v) <= AXIOMS}
    result = dict(modules=report, axioms=axioms, total_seconds=round(time.perf_counter() - start, 1), ok=not bad)
    (OUT / "report.json").write_text(json.dumps(result, indent=1) + "\n", encoding="utf8")
    print("axiom reports: %d, all within [propext, Classical.choice, Quot.sound]: %s" % (len(axioms), not bad))
    if bad:
        print(json.dumps(bad, indent=1)); sys.exit("FAILED: unexpected axioms")
    if not axioms:
        sys.exit("FAILED: the axiom audit printed nothing")
    print("Lean build passed in %.1f s" % result["total_seconds"])

if __name__ == "__main__":
    main()
