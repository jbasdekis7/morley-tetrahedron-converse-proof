# Attribution and licensing

## The mathematics

- **Quang Hung Tran** posed the conjecture proved here, as Conjecture 8.5 of *The Converse Problem for the
  Morley Tetrahedron: Counterexamples, Conjectures, and Partial Results*. The paper constructs the
  tetrahedra $T_1$ and $T_2$, proves the conjecture for every tetrahedron with a nontrivial symmetry, and
  gives the Gram-matrix formulation that this repository works with.
  [arXiv:2609.06553v3](https://arxiv.org/abs/2609.06553)

## The formal statement and earlier contributions on Left to Solve

**Left to Solve** hosts the catalogue of formal statements and its verification infrastructure.
[Problem page](https://lefttosolve.com/p/arxiv-2609.06553)

- **@AkiRA-COM-FP** contributed the Lean statement `OMA.S_arxiv_2609_06553.main`. The file
  `lean/OMAStatements/S_arxiv_2609_06553.lean` is that statement, unchanged.
  [PR #51906](https://github.com/lefttosolve2/open-math-agents/pull/51906)
- **@Air-crypto** proved the scale-free normalisation as reduction R1, licensed under Apache-2.0. The lemma
  `scale_eq_of_kernel` in `lean/MorleyTetrahedron/Physical.lean` is adapted from that proof and keeps its
  attribution in the source. [PR #140275](https://github.com/lefttosolve2/open-math-agents/pull/140275)
- **@kenja-b** contributed the pair bound, the strict triangle test and the reflection-matrix criterion in
  board note #454383 (29 November 2026). The Lean proofs of `strict_triangle`, of the pair estimates in
  `Physical.lean` and of `reflection_identity` were written from that note.

No code from pull requests that were unmerged at the time of writing is included. In particular the proof
here does not use the symmetric-case classification: every case is closed by an exclusion or by two opposite
reflections.

## This repository

**@jbasdekis7** contributed the remaining Lean development (physical bounds, interval arithmetic, orbit
reduction, certified checker, verified start cells, four-way reduction), the integer cover engines, the
certificates and the verification scripts.

## Tools

The Lean theorem prover and Mathlib are the work of the Lean and Mathlib communities.
[Lean](https://github.com/leanprover/lean4) ·
[Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

## Licence

Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

The upstream notice licenses the Lean files in the catalogue's `statements/` and `reductions/` under the
Apache License, Version 2.0. This repository includes that licence and uses it for all of its own Lean
sources, C and Python programs, certificates and documentation. [Apache License 2.0](LICENSE)

Tran's paper is quoted only through its mathematical statements and remains under its author's terms.
