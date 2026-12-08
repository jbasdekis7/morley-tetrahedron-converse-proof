# Lean 4.33.1 sources

Everything here compiles with Lean 4.33.1 (see `lean-toolchain`) and Mathlib at commit
`0df444a360eaa60ab8c11dca51a86af692955474`, with the flags `-DautoImplicit=false -DrelaxedAutoImplicit=false
-DwarningAsError=true`. The only exception is the upstream statement, which ends in `sorry` by design and is
built without the warning flag. No file uses `sorry`, `native_decide` or an extra axiom; the axiom audit
requires every audited theorem to depend on `[propext, Classical.choice, Quot.sound]` at most.

## Modules

| Module | Contents |
| --- | --- |
| `OMAStatements/S_arxiv_2609_06553.lean` | The upstream statement of Conjecture 8.5 (Gram-matrix form), unchanged |
| `OMAReductions/R_arxiv_2609_06553_R2.lean` | A four-way split of the conjecture by the largest and smallest scaled entry, in the catalogue's reduction format |
| `MorleyTetrahedron/Physical.lean` | Normalisation, pair and triangle estimates, bounds on scales and scaled entries |
| `MorleyTetrahedron/Secant.lean` | Scaled Gram coordinates, the diagonal radical, exact secant identities |
| `MorleyTetrahedron/Dyadic.lean` | Outward-rounded integer interval arithmetic at scale 2^-20 |
| `MorleyTetrahedron/Reflection.lean` | The reflection identity; two opposite nonsingular reflections give the four equalities |
| `MorleyTetrahedron/Signs.lean`, `Orbit.lean` | Kernel-minor signs; the 8-bin grid, its orbits and the reduction to canonical cells |
| `MorleyTetrahedron/ReflectionTest.lean` … `JointFrame.lean` | Certified interval predicates: rows, linear contractors, secant rows, divided rows, frames, contraction, joint kernel test |
| `MorleyTetrahedron/Leaves.lean` | Terminal tests of the tree and their soundness |
| `MorleyTetrahedron/Keys.lean`, `RootKeys.lean`, `OrbitInventory.lean` | The 12,496 canonical cells and a kernel check that they contain one representative of every orbit of the 8^6 grid |
| `MorleyTetrahedron/Certificate.lean` | The tape interpreter and its soundness theorem `run_sound`; `root` turns a complete set of accepted tapes into the conjecture |
| `MorleyTetrahedron/Interface.lean` | `conjecture_of_opposite_reflections` and `conjecture_of_cells` |
| `MorleyTetrahedron/Starts/` | Kernel replay of the 10,356 canonical cells that close with one terminal test |
| `MorleyTetrahedron/Partial.lean` | `verified_cells`, and `conjecture_of_remaining`: the conjecture follows from the other 2,140 cells |
| `Audit/` | Five scalar identities, exact-type checks against the upstream statement, and `#print axioms` for the main theorems |

`verified-starts.json` lists the keys of the verified cells (six octal digits, one bin per edge in the order
01, 02, 03, 12, 13, 23) with a summary by terminal test.

## Build

`build.py` compiles the modules one at a time in dependency order, prints the time of each, and fails unless
every `#print axioms` report stays within the three standard axioms.

With a compiled Mathlib elsewhere on disk (this is the route that was exercised for the numbers below):

```
python build.py --lean-path "<dir1><sep><dir2>..."
```

where the directories are those that hold the `.olean` files of Mathlib and its dependencies, separated like
`PATH`. With Lake (`lakefile.toml` pins the same Mathlib commit):

```
lake exe cache get
python build.py          # or simply: lake build
```

The Lake route had not been run at the time of writing. `--skip-starts` omits the kernel replay of the start
cells; `--memory-mb` passes a memory limit to Lean.

## Measured build

| Group | Modules | Seconds |
| --- | ---: | ---: |
| Upstream statement | 1 | 7 |
| Four-way reduction R2 | 1 | 10 |
| Reduction and certified checker (`Physical` … `Interface`) | 23 | 459 |
| Kernel replay of 10,356 start cells (`Starts/Part00` … `Part07`, 337 batches) | 8 | 1460 |
| `Starts/Basic`, `Partial` | 2 | 39 |
| Audits (`Audit/Arithmetic`, `Axioms`, `Starts`) | 3 | 44 |
| **Total** | **38** | **2018** |

Modules were compiled one after another on one ten-core desktop (Windows x64); each time includes about
15 s to load Mathlib. The slowest single module took 205 s. The axiom audit printed 20 reports, all within
`[propext, Classical.choice, Quot.sound]`.
