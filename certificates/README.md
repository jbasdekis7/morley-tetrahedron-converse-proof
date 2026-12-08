# Certificates

## `secant/per-cell-receipt.json`

The record of one complete run of the secant cover: the search options (8 bins, depth limit 58, node budget
3,000,000 per cell), the digest of the engine sources, the number of coarse cells closed by each screen, and
for each of the 3,663 cells that needed subdivision the number of leaves closed by each test and the number of
nodes. The replay recomputes every tree and compares it with this record. The search is deterministic, so the
record is a reproducibility check; the proof conditions (no unresolved leaf, complete binary trees) are
checked on the recomputed trees themselves.

SHA-256 `5c972720fee883a3b8ae31566b6ad6698b9fb6fdf3f63894f6c5e3c48eb09d9f`, 308,395 bytes.

## `hybrid/`

| File | Raw bytes | Compressed | SHA-256 of the raw stream |
| --- | ---: | ---: | --- |
| `tree.xz` | 143,698 | 50,832 | `fc3519a5b4d43c6d3f25cde24b7fa26164e6717e98d0f58ba616950fe23908c4` |
| `hints.xz` | 536,725 | 236,952 | `1f859d2accc90c30ca1bd13c48a9c4a3f73afd40ce24ca4f610e81ef643fa73b` |
| `rectangles.xz` | 4,680 | 1,244 | `4cb17853b26a4738e04ebfd8081be9e46c64fbf2f95d614c277bce7385df35e8` |

`manifest.json` records the node and leaf counts, the stream digests and the number of leaves of each kind.
`rectangles.json` holds the digest of the rectangle stream. The format is described in
[docs/hybrid_certificate.md](../docs/hybrid_certificate.md).
