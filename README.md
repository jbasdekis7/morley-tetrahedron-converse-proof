# The converse problem for regular Morley tetrahedra: a computer-assisted proof of Tran's Conjecture 8.5

[![DOI 10.6084/m9.figshare.35258791](https://img.shields.io/badge/DOI-10.6084%2Fm9.figshare.35258791-0969da)](https://doi.org/10.6084/m9.figshare.35258791)

Morley's theorem says that the angle trisectors of any triangle meet in an equilateral triangle. A
three-dimensional analogue trisects the six dihedral angles of a tetrahedron and obtains a *Morley
tetrahedron*. Quang Hung Tran studied the converse question: **if the Morley tetrahedron is regular, what
must the original tetrahedron look like?** He showed that it need not be regular, or even isosceles: there
are two further tetrahedra, $T_1$ and $T_2$, whose Morley tetrahedra are regular. In both there is a pair of
opposite edges such that the other four edges are equal, and he conjectured that a regular Morley tetrahedron
always forces this pattern. He proved the conjecture for every tetrahedron with a nontrivial symmetry.
Conjecture 8.5 of *The Converse Problem for the Morley Tetrahedron: Counterexamples, Conjectures, and Partial
Results* ([arXiv:2609.06553v3](https://arxiv.org/abs/2609.06553)) states the general case in terms of a
$4\times4$ Gram-type matrix of the four faces.

This repository contains a computer-assisted proof of Conjecture 8.5 in that Gram-matrix form, together with
everything needed to re-run it. The translation between the matrix statement and the geometry of the
tetrahedron is Tran's and is not re-derived here.

## The statement

Let $K$ be a real symmetric $4\times4$ matrix with unit diagonal and off-diagonal entries in $(1,2)$, and let
$H_{ij}=(3K_{ij}-K_{ij}^3)/2$. Suppose $H$ is positive semidefinite of rank 3 with a strictly positive kernel
vector, and that for some positive scales $d_i$

$$H = K\,\bigl(4\,\mathrm{diag}(d_i^2) - d\,d^{\mathsf T}\bigr)\,K .$$

Then there is a relabelling $\sigma$ of the four faces with

$$K_{\sigma0\,\sigma2}=K_{\sigma0\,\sigma3}=K_{\sigma1\,\sigma2}=K_{\sigma1\,\sigma3}.$$

The exact formal statement is `OMA.S_arxiv_2609_06553.main` in
[lean/OMAStatements/S_arxiv_2609_06553.lean](lean/OMAStatements/S_arxiv_2609_06553.lean), contributed to the
Left to Solve catalogue by @AkiRA-COM-FP.

## What is proved, and how each part is verified

The proof has a mathematical reduction and a finite computation. They are verified to different standards, and
this section says exactly which.

**1. The reduction is formally verified in Lean 4.33.1.** Every theorem below is checked by the Lean kernel
and depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| Formal result | Where |
| --- | --- |
| From Tran's hypotheses to physical bounds: the scaled entries $x_{ij}=d_iK_{ij}d_j$ lie in $[3/16,1]$, with the pair, triangle and scale estimates | [Physical.lean](lean/MorleyTetrahedron/Physical.lean) |
| Two opposite nonsingular reflection matrices force the four cross-edge equalities | [Reflection.lean](lean/MorleyTetrahedron/Reflection.lean) |
| The domain $[3/16,1]^6$ is covered by an $8^6$ grid; relabelling reduces it to 12,496 canonical cells, and the conjecture follows once every canonical cell is excluded | [Orbit.lean](lean/MorleyTetrahedron/Orbit.lean), [OrbitInventory.lean](lean/MorleyTetrahedron/OrbitInventory.lean), `conjecture_of_cells` in [Interface.lean](lean/MorleyTetrahedron/Interface.lean) |
| Soundness of an executable interval checker: any accepted tape of bisections and terminal tests excludes its cells | [Leaves.lean](lean/MorleyTetrahedron/Leaves.lean), [Certificate.lean](lean/MorleyTetrahedron/Certificate.lean) |
| The statement proved by the secant cover implies the conjecture | `conjecture_of_opposite_reflections` in [Interface.lean](lean/MorleyTetrahedron/Interface.lean) |
| A four-way split of the conjecture by the largest and smallest scaled entry | [R_arxiv_2609_06553_R2.lean](lean/OMAReductions/R_arxiv_2609_06553_R2.lean) |

**2. The finite computation is complete, with zero unresolved cases, in exact integer arithmetic outside Lean.**
Two independent certificates cover the whole domain.

- **Secant cover (primary, self-contained).** An adaptive branch-and-bound over all 12,496 canonical cells
  visits **2,711,301 nodes** and ends with **0 unresolved leaves**, 0 budget exits and 0 compact-face exits.
  Every leaf is either excluded by a necessary condition or closed by two opposite reflection determinants
  (252 leaves). It is replayed by two engines that must agree on every cell: the original 64-bit engine built
  with trapping checks for overflow, invalid shifts, division, conversion and bounds, and a second build whose
  interval primitives use checked signed 128-bit products with checked narrowing and a pure-integer square
  root. [Replay](verifiers/secant/replay.py) · [Engine](verifiers/secant/engine/quotient_cover.c)
- **Hybrid certificate (independent).** A stored tree of **143,698 nodes and 78,097 leaves**
  (289,028 bytes compressed) over the same 12,496 cells. Each leaf names one terminal test, which is
  re-evaluated on its box. Two replays accept all leaves in about 22 seconds each. They share the checks of the
  ordinary, dual, polynomial and mixed-secant leaves and differ on the distance leaves, which one replay
  evaluates in C and the other in arbitrary-precision Python.
  [Replay](verifiers/hybrid/replay.py) · [Streams](certificates/hybrid) · [Terminal tests](docs/hybrid_certificate.md)

**3. Part of the finite computation is also verified inside the Lean kernel.** The certified interval checker
of item 1 was run by the kernel on every canonical cell that closes with a single terminal test:
**10,356 of the 12,496 canonical cells, which represent 221,813 of the 262,144 labeled cells (84.6%)**. Lean then proves the
conjecture conditional on the remaining 2,140 cells (`conjecture_of_remaining` in
[Partial.lean](lean/MorleyTetrahedron/Partial.lean)).

**What is not done.** The remaining 2,140 cells are verified by the integer programs of item 2 but not by the
Lean kernel. Running the certified checker on them inside the kernel, without `native_decide`, is estimated at
115 to 123 hours of single-threaded kernel time; [docs/lean_kernel_profile.md](docs/lean_kernel_profile.md)
gives the measurements. The correspondence between the C engines and the mathematics is argued in
[docs/argument.md](docs/argument.md) and tested by the symbolic and rational checks, but it is not a formal
proof about the C code. The result is therefore a computer-assisted proof whose reduction is machine-checked
and whose finite part is independently replayed. It has not been peer reviewed.

## Reproduce it

Requirements: Python 3.10 or newer, a 64-bit C compiler (clang or gcc), and SymPy for the symbolic step.

```
python -m pip install -r requirements.txt
python verify.py
```

`verify.py` checks every file against [SHA256SUMS.txt](SHA256SUMS.txt), replays the secant cover with both
engines, replays the hybrid certificate twice, expands 93 polynomial identities, and runs the rational tests
of the interval engine. It takes about two minutes on a ten-core desktop and prints one `PASS` line per step.

The Lean part needs Lean 4.33.1 (pinned in [lean/lean-toolchain](lean/lean-toolchain)) and a compiled
Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`:

```
python verify.py --lean --lean-path "<directories with Mathlib's compiled modules>"
```

See [lean/README.md](lean/README.md) for the Lake route, module list and timings. The kernel replay of the
10,356 cells takes about half an hour; `--skip-starts` leaves it out.

The integer engines were built and run on Windows x64 with clang. The build script also has a path for
Linux and macOS (`verifiers/toolchain.py`). The C sources pass a compiler syntax check for those targets, but
the libraries have not been built or run there yet. On a platform whose floating-point
code generation differs, the search may choose different preconditioners and so different trees; the cover is
still checked for completeness, and `verifiers/secant/replay.py --allow-drift` accepts node counts that differ
from the stored receipt.

## Repository layout

| Path | Contents |
| --- | --- |
| [docs/argument.md](docs/argument.md) | The mathematical argument, from the statement to the necessary conditions used by the cover |
| [docs/hybrid_certificate.md](docs/hybrid_certificate.md) | Format and terminal tests of the hybrid certificate |
| [docs/verification_report.md](docs/verification_report.md) | What each check does and the numbers it produced |
| [docs/lean_kernel_profile.md](docs/lean_kernel_profile.md) | Why the full finite check does not fit in the Lean kernel within ordinary limits |
| [lean/](lean) | Lean 4.33.1 sources: statement, reduction, certified checker, verified start cells, audits |
| [verifiers/](verifiers) | Exact-integer replays and independent checks |
| [certificates/](certificates) | The secant cover's per-cell receipt and the hybrid certificate streams |
| [verify.py](verify.py) | One command for all of the above |

## Attribution and prior art

- **Quang Hung Tran** posed Conjecture 8.5, proved the classification in the symmetric case, and gave the
  Gram-matrix formulation used here. [arXiv:2609.06553v3](https://arxiv.org/abs/2609.06553)
- **@AkiRA-COM-FP** contributed the Lean statement `OMA.S_arxiv_2609_06553.main` to the Left to Solve
  catalogue. [PR #51906](https://github.com/lefttosolve2/open-math-agents/pull/51906)
- **@Air-crypto** proved the scale-free normalisation (reduction R1, Apache-2.0). The finite normalisation
  lemma in `Physical.lean` is adapted from it.
  [PR #140275](https://github.com/lefttosolve2/open-math-agents/pull/140275)
- **@kenja-b** contributed the pair bound, the strict triangle test and the reflection criterion in
  Left to Solve board note #454383. The corresponding Lean proofs here were written from that note.
  [Problem page](https://lefttosolve.com/p/arxiv-2609.06553)
- The compiler and library are the work of the **Lean** and **Mathlib** communities.

Full credits and licence terms are in [NOTICE.md](NOTICE.md). The repository is licensed under the
[Apache License 2.0](LICENSE).

## How to cite

Release v1.0.0 is archived on Figshare with a permanent DOI.

> Basdekis, James (2026). *The converse problem for regular Morley tetrahedra: a computer-assisted proof of
> Tran's Conjecture 8.5* (v1.0.0). figshare. Software. https://doi.org/10.6084/m9.figshare.35258791

Machine-readable metadata is in [CITATION.cff](CITATION.cff). Please also cite Tran's paper,
[arXiv:2609.06553](https://arxiv.org/abs/2609.06553), which poses the conjecture.
