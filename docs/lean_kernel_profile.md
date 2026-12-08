# Why the full finite check is not run inside the Lean kernel

The Lean development contains a certified interval checker: a function that replays a tape of bisections and
terminal tests, with a proof that an accepted tape excludes its cells
([Certificate.lean](../lean/MorleyTetrahedron/Certificate.lean)). A complete tape for all 12,496 canonical
cells was produced during development (234,682 nodes, 123,589 leaves); a native replay of it took about
2.5 seconds. Inside the Lean kernel, without `native_decide`, the same replay is far too slow. This note
records the measurements behind that statement. The tape itself is not part of this repository: the kernel
has checked the 10,356 cells that close with one test and a random sample of 200 further actions.

All timings are single-threaded kernel type-checking times with Lean 4.33.1 and the strict flags, on one
ten-core desktop (Windows x64). They are measurements on one machine, not bounds.

## What a "reasonable" budget is

The Left to Solve catalogue checks one proof file with `timeout 1800 lake env lean` and no thread flags, a
512 KiB limit on the file and about 7 GB of memory. Two facts make this a single-threaded budget:

- eight independent `decide +kernel` theorems of about 5 s each took 42.4 s with `-j1` and 41.8 s with `-j8`;
- with `-DElab.async=true -j8` they took 38.4 s, against 38.6 s with plain defaults.

So kernel reductions of separate declarations are not run in parallel, and 30 minutes means 30 minutes of one
core.

## The certified scalar checker: 115 to 123 hours

The complete tape was cut into single actions and 200 of them, drawn uniformly at random, were checked as
separate kernel theorems. All 200 passed, in 353 s in total.

| Action | Sampled | Mean kernel time | Count in the tape | Estimated total |
| --- | ---: | ---: | ---: | ---: |
| bisection (overhead only) | 96 | 0.06 s | 111,093 | 6,100 s |
| root guard | 9 | 0.06 s | 9,729 | 600 s |
| joint/dual test, no contraction | 15 | 0.37 s | 12,915 | 4,700 s |
| contraction test, 0 preliminary rounds | 44 | 1.07–1.74 s | 51,859 | 82,600 s |
| 1 round | 24 | 4.45–6.34 s | 35,144 | 196,600 s |
| 2 rounds | 10 | 8.96–12.0 s | 8,166 | 83,100 s |
| 3 rounds | 2 | 16.0 s | 3,341 | 53,300 s |

- The plain sample mean is 1.766 s per action, which gives **414,000 s (115 h)** for the tape. Stratifying by
  the kind of action gives **443,000 s (123 h)**.
- One full contraction pass costs about 4.5 s. It consists of a few thousand scalar interval operations at
  roughly 1 ms each: the kernel evaluates structure-based integer arithmetic by term reduction, and only raw
  natural-number literals are accelerated. There is no single hot spot.
- Memory is a second limit. The kernel keeps the intermediate terms of a declaration alive until it ends.
  With one action per declaration the peak working set was 6.2 GB (including the memory-mapped library); the
  original 256-action segments passed 12.5 GB.
- The work is concentrated. 37 of the 12,496 cells hold half of it, and two single cells need about 8 hours
  each. Splitting the conjecture along the grid therefore cannot bring every piece under 30 minutes.

What does fit is the set of cells that close with a single test: 10,356 cells, replayed in the kernel in
[lean/MorleyTetrahedron/Starts](../lean/MorleyTetrahedron/Starts) (see [lean/README.md](../lean/README.md)
for the measured build time).

## The four-way split

[R_arxiv_2609_06553_R2.lean](../lean/OMAReductions/R_arxiv_2609_06553_R2.lean) splits the conjecture by the
largest and the smallest scaled entry \(x=d_iK_{ij}d_j\), at bin boundaries of the grid, so that no box
straddles a cut. It balances the work well, but each part is still tens of hours:

| Part | Condition on the six scaled entries | Canonical cells | Share of kernel time | Kernel time |
| --- | --- | ---: | ---: | ---: |
| H1 | all below 51/64 | 2,451 | 20.3 % | 25 h |
| H2 | some at least 51/64, all below 115/128 | 3,380 | 27.5 % | 34 h |
| H3 | some at least 115/128, some below 89/128 | 6,610 | 26.2 % | 32 h |
| H4 | some at least 115/128, all at least 89/128 | 55 | 26.0 % | 32 h |

## Bit-packed checking: about 4.6 hours for the hybrid certificate, by estimate

A different style of kernel computation packs one quantity for many boxes into the 64-bit lanes of a single
large natural number, so that each accelerated big-number operation advances every box at once. Prototypes of
this style were built for some terminal tests of the hybrid certificate during this project. They are not part
of this repository, and no complete packed proof was assembled. The rates below are therefore an estimate of
what such a proof would cost, not a result.

| Terminal tests of the hybrid certificate (remaining hard cells) | Count | Best measured kernel rate | Estimated time |
| --- | ---: | --- | ---: |
| mixed secant, scalar | 148,235 weighted terms | 34.6 ms per term | 5,130 s |
| ordinary | 6,055 | 0.37 s and 1.22 s (scalar) | 5,650 s |
| dual | 7,409 | 0.37 s (scalar) | 2,740 s |
| polynomial | 1,857 | 0.84 s (scalar) | 1,560 s |
| distance | 2,418 sign calls | 41 ms (packed) | 100 s |
| root guards | 9,729 | 0.06–0.10 s | 600–1,000 s |
| stream decoding | 78,097 leaves | 7.8 ms | 610 s |

The 0.06 s, 0.37 s and 1.22 s rates come from the sample above; the other rates are single-run timings
recorded during development. The sum is about **16,600 s (4.6 h)**. A packed mixed-secant kernel reached 4.586 s per 1,024 two-term boxes,
against 70.9 s for the scalar one, which would cut the first line to about 330 s; it handled a single edge and
two terms only. Raw lane arithmetic reaches about 1 µs per lane-product on wide words, with 45–55 µs of fixed
overhead per forced step.

The other side of this trade is size. Tests that the kernel can evaluate quickly need their weights stored,
and numeric literals are the densest data a Lean file can carry under the catalogue's rules (two source bytes
per data byte in hexadecimal; string literals are not allowed). The certificates then take 443 to 578 KB
before any proof code, against a 512 KiB limit per file. Removing the stored weights and letting the kernel
find its own tests multiplies the mixed leaves by about 6.6 on a sample.

## Summary

| Route | Bytes | Kernel time | Status |
| --- | --- | --- | --- |
| Certified scalar checker, complete tape | fits in one file | 115–123 h | sound and complete, far too slow |
| Same, split four ways | fits | 25–34 h per part | too slow |
| Cells closed by one test | fits | about half an hour | **done: 10,356 of 12,496 cells** |
| Bit-packed checkers for the hybrid certificate | 1.3–1.6 times one file | about 4.6 h by estimate | not assembled |

The finite part of the proof is therefore verified by the exact-integer programs in
[verifiers/](../verifiers), which take about two minutes, and only partly by the Lean kernel.
