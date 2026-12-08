# Verification report

This report lists every check in the repository, what it establishes, and the numbers it produced on the
reference run (Windows x64, Python 3.12, clang 22.1.4 from the Lean 4.33.1 toolchain, Lean 4.33.1, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`). `python verify.py` reruns the first five; `--lean` adds the sixth.

## 1. Secant cover

[verifiers/secant/replay.py](../verifiers/secant/replay.py) enumerates the 8^6 coarse boxes of
\([3/16,1]^6\), partitions them into orbits of the 24 relabellings by brute force, and searches one box per
orbit. The enumeration is independent of the search code. Burnside's lemma gives the same count:
\((8^6+9\cdot8^4+14\cdot8^2)/24=12{,}496\).

| Measure | Value |
| --- | ---: |
| Canonical cells | 12,496 |
| Closed by a coarse screen | 8,833 |
| Needing subdivision | 3,663 |
| Tree nodes | 2,711,301 |
| Terminal leaves | 1,357,482 |
| Unresolved leaves (depth or unit width) | **0** |
| Budget exits | **0** |
| Compact-face exits | **0** |
| Opposite-reflection exits | 252 |

Leaves by closing test: secant residual 742,456 · kernel sign 225,485 · secant linear system 144,571 ·
divided rows 123,066 · diagonal 80,205 · normal Gram 30,073 · distance 6,333 · edge 3,126 · mixed 1,772 ·
opposite reflections 252 · stabiliser order 143. For every subdivided cell the number of nodes plus one equals
twice the number of leaves, as a complete binary tree requires.

Two builds of the engine run every cell and must agree with each other and with the stored per-cell record:

- the original 64-bit engine, compiled with trapping checks for signed overflow, division by zero, invalid
  shifts, out-of-range conversions, array bounds, pointer overflow, alignment and object size. It completed
  without a trap;
- a second build in which multiplication, division, squaring and square roots of intervals go through checked
  signed 128-bit products with checked narrowing to 64 bits and a pure-integer square root
  ([checked_dyadic.h](../verifiers/secant/engine/checked_dyadic.h)), driven by an independent iterative
  traversal ([audit_exports.c](../verifiers/secant/engine/audit_exports.c)).

**Arithmetic finding.** A comment in `quotient_cover.c` says that all intermediate quantities are below 100 in
absolute value. That is false. The widened engine recorded an interval endpoint of 2,408,461,631,488 ticks,
which is 2,296,888 in real units: a small, sign-definite pivot can give a large quotient before it is
intersected with a short physical interval. The largest tracked raw product was 106,671,175,469,261 and the
largest square-root input 14,293,651,161,088. All of these fit in 64 bits, every narrowing check passed, and
the trapping build confirms the original arithmetic never overflowed on this run. This justifies the
arithmetic for the enumerated domain only; a formalisation with bounded integers needs its own bounds.

## 2. Hybrid certificate

[verifiers/hybrid/replay.py](../verifiers/hybrid/replay.py) walks the stored tree, checks that it consists of
exactly one complete binary tree per canonical cell, and re-evaluates every leaf on its box. The streams must
be consumed exactly and match their digests.

| Measure | Value |
| --- | ---: |
| Canonical cells | 12,496 |
| Nodes | 143,698 |
| Leaves | 78,097 |
| Mixed-secant leaves / weighted terms | 50,116 / 148,292 |
| Ordinary leaves (opcodes 1, 2, 3, 5, 6, 7, 12, 13) | 23,258 |
| of which dual-index leaves | 7,887 |
| Distance leaves | 2,851 |
| Polynomial leaves | 1,858 |
| Opposite-reflection leaves | 14 |
| Leaves evaluated on an enclosing box | 1,153 |

Both replays accepted all 78,097 leaves, with identical tallies. They are not fully independent of each
other: they share the tree walk and the checks of the ordinary, dual, polynomial and mixed-secant leaves
(C routines for the geometric screens and the secant rows, Python for the dual scores and the polynomial
bound). They differ on the 2,851 distance leaves, which the `guided` replay evaluates in C (2,434 tensor sign
calls, 4,787 row-band evaluations, 2,427 rectangle checks) and the `rectangles` replay evaluates in
arbitrary-precision Python (2,832 distinct claims).

The hybrid certificate and the secant cover are independent of each other in the stronger sense: different
trees, different terminal tests (stored weights and scale rectangles against a recomputed search), and
different engine variants.

## 3. Symbolic identities

[verifiers/checks/symbolic_identities.py](../verifiers/checks/symbolic_identities.py) expands 93 polynomial
identities over the rationals with SymPy and requires each to vanish: the diagonal quadratic and its
discriminant, the centred Taylor remainder, discriminant concavity, the diagonal and residual secants, the
distance, ellipse and scale-moment identities, the normal map, the kernel cofactor orientation, the normal
Schur complements, the reflection identity on all six edges (18), the divided norm and divided rows on all six
edges (30), and the polynomial behind the common-scale distance leaves on all six pairs (6).

## 4. Rational tests of the interval engine

[verifiers/checks/rational_checks.py](../verifiers/checks/rational_checks.py) drives the widened engine one
operation at a time and compares against independent references.

| Test | Count |
| --- | ---: |
| Interval primitives against exact rationals | 9,514 |
| Row boxes | 228 |
| of which crossing the discriminant boundary \(\Delta=1\) | 30 |
| of which with an ineligible centre | 13 |
| Row enclosures of 160-bit references | 2,576 |
| Six-edge system enclosures of 160-bit references | 14,064 |
| Derivative points / secant endpoint pairs | 208 / 148 |
| Secant difference checks | 888 |

[verifiers/checks/predicate_probes.py](../verifiers/checks/predicate_probes.py) builds exact rational
configurations with known answers: 59 matrices with a same-sign kernel, 67 with a mixed-sign kernel and 42
degenerate ones for the kernel-minor screen; 20 admissible and 3 impossible unit-normal configurations for the
normal Gram screen; 48 random configurations where the opposite-reflection exit fired, each confirmed by exact
determinants, and 5 exactly singular ones where it did not; and the regular solution, which every screen
retains.

## 5. File manifest

[SHA256SUMS.txt](../SHA256SUMS.txt) lists every file of the repository. The engines additionally pin the
digest of the secant sources (`0c4b57a2…bb1b6`) and of its per-cell record, and the hybrid replay pins its
three streams through `certificates/hybrid/manifest.json`.

## 6. Lean

[lean/build.py](../lean/build.py) compiled all 38 modules with the flags `-DautoImplicit=false
-DrelaxedAutoImplicit=false -DwarningAsError=true` in 2018 s (34 minutes), one module at a time.

- **Exact types.** `Audit/Axioms.lean` and `Audit/Starts.lean` restate four implications against
  `type_of% @OMA.S_arxiv_2609_06553.main`: from the secant cover's conclusion, from the exclusion of all
  canonical cells, from the four parts of the reduction R2, and from the cells outside the verified list.
- **Axioms.** 20 `#print axioms` reports, each within `[propext, Classical.choice, Quot.sound]`:
  `MorleyCoverAudit.Arithmetic.centered_radicand`, `MorleyCoverAudit.Arithmetic.diagonal_discriminant`, `MorleyCoverAudit.Arithmetic.diagonal_secant`, `MorleyCoverAudit.Arithmetic.discriminant_chord`, `MorleyCoverAudit.Arithmetic.residual_secant`, `CompactLP.root`, `CompactLP.run_sound`, `Cover.opposite_reflections_pattern`, `Cover.reflection_identity`, `ForestLeaf.checkLeaf_sound`, `Geometry.Seeds.rootHeaders_cover`, `Interface.conjecture_of_cells`, `Interface.conjecture_of_opposite_reflections`, `Orbit.root_of_cells`, `Starts.conjecture_of_remaining`, `Starts.verifiedKeys_length`, `Starts.verified_cells`, `physical_edge_box`, `strict_triangle`, `R_arxiv_2609_06553_R2.main`.
- **Kernel replay.** 10,356 canonical cells (221,813 of the 262,144 labeled cells) in 337 batches, each batch one
  `decide +kernel` over the certified checker: 1460 s for the 8 batch files. The verified list has length
  10,356 by a kernel-checked theorem (`verifiedKeys_length`).
- **No escape hatches.** The sources contain no `sorry` (other than the upstream statement's own body),
  no `native_decide` and no added axioms.

## What these checks do not cover

- The C engines are not formally verified. Their correspondence with the mathematics is the subject of
  [argument.md](argument.md) and of the tests in sections 3 and 4.
- The Lean kernel has replayed 10,356 of the 12,496 canonical cells. The other 2,140 are covered by sections
  1 and 2 only. See [lean_kernel_profile.md](lean_kernel_profile.md).
- The integer engines were run on one platform (Windows x64). The C sources pass a syntax check for Linux
  x86-64, Linux ARM64 and macOS ARM64 targets, but the libraries were not built or run there.
- The Lake route for the Lean build is configured but was not run; the build was done against a precompiled
  Mathlib passed with `--lean-path`.
