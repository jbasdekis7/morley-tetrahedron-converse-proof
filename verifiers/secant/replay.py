#!/usr/bin/env python3
"""Replay the secant cover over the whole domain in exact integer arithmetic.

The domain [3/16, 1]^6 is cut into 8^6 closed boxes. One box per orbit of the 24 relabellings is
searched by an adaptive branch-and-bound: a box is either excluded by a necessary condition, closed by
two opposite nonsingular reflection matrices (which force the four cross-edge equalities), or bisected.
The proof conditions checked here are:

  * every one of the 12,496 orbit representatives is examined (the orbits are enumerated independently);
  * no tree ends in an unresolved leaf (depth or unit-width) and none runs out of budget;
  * every tree is a complete binary tree (nodes + 1 = 2 x leaves).

Two engines run on every cell and must agree with each other and with the stored per-cell receipt:
the original 64-bit engine compiled with trapping arithmetic checks, and a second build whose interval
primitives use checked signed 128-bit products with checked narrowing and a pure-integer square root.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent))
import toolchain

ENGINE = HERE / "engine"
RECEIPT = ROOT / "certificates" / "secant" / "per-cell-receipt.json"
SOURCES = ("quotient_cover.c", "quotient_geometry.h", "quotient_divided.h", "quotient_secant.h")
SOURCE_DIGEST = "0c4b57a2d55b3d3690cd5c336c41d17e7419417a66448d4052400dba354bb1b6"
RECEIPT_DIGEST = "5c972720fee883a3b8ae31566b6ad6698b9fb6fdf3f63894f6c5e3c48eb09d9f"
UNIT = 1 << 20
LL = ct.c_longlong
LP = ct.POINTER(LL)
IP = ct.POINTER(ct.c_int)
SIX = LL * 6
LABELS = list(combinations(range(4), 2))
GROUP = [tuple(LABELS.index(tuple(sorted((p[i], p[j])))) for i, j in LABELS) for p in permutations(range(4))]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked_source():
    """The widened engine: the same predicates above checked 128-bit interval primitives."""
    src = (ENGINE / SOURCES[0]).read_text(encoding="utf8")
    core = (ENGINE / "checked_dyadic.h").read_text(encoding="utf8") + "\n" + src[src.index("static int disjoint("):]
    # Conversion of a suggested floating-point coefficient to a dyadic integer is checked as well.
    old = "Int b=(Int)(unit*a[i][6+k]/norm);out[i][k]=box(b,b);"
    assert core.count(old) == 1
    core = core.replace(old, "double f=unit*a[i][6+k]/norm; demand(__builtin_isfinite(f));"
                             "demand(f>=-unit-1 && f<=unit+1); Int b=(Int)f;"
                             "demand(mag(b)<=unit); max_coefficient=upper(max_coefficient,mag(b));"
                             "out[i][k]=box(b,b);")
    core += "\n" + (ENGINE / "audit_exports.c").read_text(encoding="utf8")
    if toolchain.WINDOWS:   # freestanding link: supply the one runtime routine the compiler may call
        core += ("\nvoid *memcpy(void *p,const void *q,unsigned long long n){"
                 "volatile unsigned char *a=p;const unsigned char *b=q;"
                 "for(unsigned long long i=0;i<n;++i)a[i]=b[i];return p;}\n")
    return core


def build():
    assert digest(b"".join((ENGINE / n).read_bytes() for n in SOURCES)) == SOURCE_DIGEST, "engine sources changed"
    stock = toolchain.build(ENGINE / SOURCES[0], "secant-stock", traps=True, extra_traps=True)
    folder = toolchain.BUILD / "secant-checked"
    folder.mkdir(parents=True, exist_ok=True)
    text = checked_source()
    target = folder / "checked.c"
    if not target.is_file() or target.read_text(encoding="utf8") != text:
        target.write_text(text, encoding="utf8", newline="\n")
    checked = toolchain.build(target, "secant-checked", defines=["-DAUDIT_SECANT"], traps=True, include=[ENGINE])
    return str(stock), str(checked)


def load(paths):
    stock, checked = (ct.CDLL(p) for p in paths)
    for obj in (stock, checked):
        obj.screen.argtypes = [LP, LP]
        obj.tree.argtypes = [LP, LP, ct.c_int, LL, LP, LP, IP]
        obj.tree.restype = None
    checked.audit_tree.argtypes = [LP, LP, ct.c_int, LL, LP, IP]
    checked.audit_tree.restype = None
    checked.audit_metrics.argtypes = [LP]
    checked.audit_metrics.restype = None
    return stock, checked


def all_representatives(n):
    """One box per orbit, found by exhausting all n^6 boxes; independent of the search code."""
    seen = set()
    for key in product(range(n), repeat=6):
        if key in seen:
            continue
        orbit = {tuple(key[i] for i in perm) for perm in GROUP}
        assert seen.isdisjoint(orbit)
        seen.update(orbit)
        yield max(orbit)
    assert len(seen) == n ** 6


def bounds(key, n):
    a, b = 3 * UNIT // 16, 13 * UNIT // 16
    assert b % n == 0
    return SIX(*(a + i * (b // n) for i in key)), SIX(*(a + (i + 1) * (b // n) for i in key))


def order(key):
    """Weak orderings that may be imposed inside a box: only from relabellings fixing its bin vector."""
    masks = [0] * 6
    for p in GROUP:
        if key != tuple(key[i] for i in p):
            continue
        for i, j in enumerate(p):
            if i != j:
                assert j > i
                masks[i] |= 1 << j
                break
    return (ct.c_int * 6)(*masks)


_LIBS = None


def _init(paths):
    global _LIBS
    _LIBS = load(paths)


def _cells(job):
    n, depth, budget, keys = job
    stock, checked = _LIBS
    out = []
    spent = [0.0, 0.0]
    for key in keys:
        a, b = bounds(key, n)
        mask = order(key)
        first, second = (LL * 16)(), (LL * 16)()
        t = time.perf_counter()
        stock.tree(a, b, depth, budget, first, (LL * 12)(), mask)
        spent[0] += time.perf_counter() - t
        t = time.perf_counter()
        checked.audit_tree(a, b, depth, budget, second, mask)
        spent[1] += time.perf_counter() - t
        out.append((key, list(first), list(second)))
    metrics = (LL * 4)()
    checked.audit_metrics(metrics)
    return out, list(metrics), spent


def run(jobs=None, quiet=False):
    say = (lambda *a: None) if quiet else (lambda *a: print(*a, flush=True))
    started = time.perf_counter()
    raw = RECEIPT.read_bytes()
    assert digest(raw) == RECEIPT_DIGEST, "per-cell receipt changed"
    ref = json.loads(raw)
    cfg = ref["options"]
    n, depth, budget = cfg["bins"], cfg["depth"], cfg["budget"]
    assert ref["source_sha256"] == SOURCE_DIGEST and cfg["sample"] == 0 and cfg["failed_from"] is None
    paths = build()
    stock, checked = load(paths)
    initial = [0] * 14
    cells = []
    for key in all_representatives(n):
        a, b = bounds(key, n)
        reason = stock.screen(a, b)
        assert reason == checked.screen(a, b), ("engines disagree on a coarse box", key)
        initial[reason] += 1
        if reason == 0:
            cells.append(key)
    assert sum(initial) == 12496
    archive = {tuple(entry["idx"]): entry["counts"] for entry in ref["records"]}
    matches_receipt = initial == ref["initial_counts"] and set(cells) == archive.keys()
    say("coarse boxes: %d orbit representatives, %d closed directly, %d need subdivision"
        % (sum(initial), sum(initial) - len(cells), len(cells)))
    jobs = jobs or max(1, (os.cpu_count() or 2) - 1)
    chunks = [(n, depth, budget, cells[i:i + 16]) for i in range(0, len(cells), 16)]
    total = [0] * 16
    metrics = [0] * 4
    seconds = [0.0, 0.0]
    done = 0
    with ProcessPoolExecutor(jobs, None, _init, (paths,)) as pool:
        for out, part, spent in pool.map(_cells, chunks):
            for key, first, second in out:
                assert first == second, ("engines disagree on a tree", key)
                assert first[0] == 0, ("unresolved leaf", key)
                assert first[14] == 0, ("budget exhausted", key)
                assert 2 * sum(first[:14]) == first[15] + 1, ("incomplete binary tree", key)
                matches_receipt = matches_receipt and archive.get(key) == first
                total = [v + w for v, w in zip(total, first)]
            metrics = [max(v, w) for v, w in zip(metrics, part)]
            seconds = [v + w for v, w in zip(seconds, spent)]
            done += len(out)
            if done % 800 < 16:
                say("  %d of %d adaptive cells, %d nodes" % (done, len(cells), total[15]))
    matches_receipt = matches_receipt and total == ref["counts"]
    labels = ref["labels"]
    result = dict(
        coarse_cells=sum(initial), closed_directly=sum(initial) - len(cells), adaptive_cells=len(cells),
        nodes=total[15], leaves=sum(total[:14]), unresolved_leaves=total[0], budget_leaves=total[14],
        reflection_exits=total[labels.index("opposite_reflections")],
        compact_face_exits=total[labels.index("certified_face")],
        exits={labels[i]: total[i] for i in range(14)},
        matches_reference_receipt=matches_receipt,
        max_tracked_product=metrics[0], max_box_endpoint=metrics[1], max_isqrt_input=metrics[2],
        max_dyadic_preconditioner_coefficient=metrics[3], signed_64_max=2 ** 63 - 1,
        compiler=toolchain.version(), arithmetic_traps=toolchain.trap_flags(True),
        engine_cpu_seconds=dict(trapping_64_bit=round(seconds[0], 1), checked_128_bit=round(seconds[1], 1)),
        wall_seconds=round(time.perf_counter() - started, 1), processes=jobs)
    assert result["unresolved_leaves"] == 0 and result["budget_leaves"] == 0
    assert result["max_box_endpoint"] < 2 ** 63 - 1
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=0, help="parallel processes (default: all cores but one)")
    ap.add_argument("--allow-drift", action="store_true",
                    help="accept node counts that differ from the stored receipt (other floating-point targets)")
    ap.add_argument("--json", type=Path, help="write the result here")
    a = ap.parse_args()
    result = run(a.jobs or None)
    print(json.dumps(result, indent=1))
    if a.json:
        a.json.write_text(json.dumps(result, indent=1) + "\n", encoding="utf8")
    if not result["matches_reference_receipt"] and not a.allow_drift:
        sys.exit("The cover is complete, but its node counts differ from the stored receipt (see --allow-drift).")
    print("secant cover: PASS (%d nodes, 0 unresolved leaves)" % result["nodes"])


if __name__ == "__main__":
    main()
