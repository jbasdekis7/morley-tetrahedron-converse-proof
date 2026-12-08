# Exact-integer verifiers

All programs here work in integer arithmetic on dyadic intervals with unit 2^-20 and need Python
assertions enabled (do not run them with `-O`). `python ../verify.py` runs them all.

| Program | What it establishes |
| --- | --- |
| `secant/replay.py` | The secant cover is complete: all 12,496 canonical cells, 2,711,301 nodes, no unresolved leaf. Two builds of the engine run every cell and must agree: the original 64-bit engine with trapping arithmetic checks, and a build with checked 128-bit interval primitives. |
| `hybrid/replay.py` | The stored 143,698-node certificate is accepted leaf by leaf, by a replay with C distance checks (`--kind guided`) and by one with arbitrary-precision Python distance checks (`--kind rectangles`). |
| `checks/symbolic_identities.py` | 93 polynomial identities used in the argument vanish identically (SymPy). |
| `checks/rational_checks.py` | The interval primitives, row enclosures and six-edge systems of the engine contain independent rational and 160-bit references. |
| `checks/predicate_probes.py` | Four screens of the engine behave correctly on exact rational configurations with known answers. |

`toolchain.py` finds a C compiler and builds the engines as shared libraries under `.build/`. The engines are
freestanding C: 64-bit integers, `__int128` in the widened build, and one use of a floating-point square root
whose result is corrected by exact integer comparison. Floating point is otherwise used only to propose
dyadic preconditioners, which need no accuracy for soundness.

## Sources

- `secant/engine/quotient_cover.c` with `quotient_geometry.h`, `quotient_divided.h`, `quotient_secant.h`:
  the secant cover engine. `checked_dyadic.h` replaces its interval primitives in the widened build, and
  `audit_exports.c` adds an independent iterative traversal and test entry points.
- `hybrid/native/`: the engine variant used by the certificate (`hull_cover.c` and headers), the distance
  routines (`engine.c`, `guided.c`), the geometric screens (`hint_leaf.c`) and the secant rows at an anchor
  (`columns.c`).
- `hybrid/*.py`: stream reader, box geometry, the polynomial-leaf evaluator, exact row extrema and the
  Python distance evaluator.
