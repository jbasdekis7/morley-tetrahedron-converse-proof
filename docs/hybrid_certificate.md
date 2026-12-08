# The hybrid certificate: format and terminal tests

The hybrid certificate is a stored proof tree over the same 12,496 canonical cells as the secant cover. It has
143,698 nodes and 78,097 leaves. Each leaf records which terminal test closes its box, and the replay
re-evaluates that test on the box. This note describes the stream format, the meaning of every terminal test
and the argument behind the one family of tests that does not appear in [argument.md](argument.md), the
common-scale distance test. [Replay](../verifiers/hybrid/replay.py) · [Streams](../certificates/hybrid)

Put \(P=DKD\), \(G=4I-J\) and \(N=PGP\). The four diagonal equations are \(D_i=N_{ii}-P_{ii}=0\). The six
mixed equations are \(F_{ij}=P_{ij}^3+P_{ii}P_{jj}(2N_{ij}-3P_{ij})=0\). Symmetry of \(P\) and these equations
follow from the Gram hypotheses of Conjecture 8.5. The physical frame supplies \(3/16<s_i=P_{ii}\le1/2\),
\(s_i<x_{ij}=P_{ij}<2\sqrt{s_i s_j}\), \(3s_i<4s_j\), and \(24\sum_i s_i>23\). The upper pair bound uses
\(K_{ij}<2\) and the positive scales. The other bounds are derived in [argument.md](argument.md).

## Stream format

`tree.xz` is one byte per node in preorder, with one complete binary tree for each canonical cell in ascending
order. Bytes 128 through 133 give the coordinate to bisect; both closed halves are visited. Every other byte is
a terminal opcode. Data for a terminal is read from `hints.xz` as unsigned base-128 little-endian integers:

| Opcode | Data in `hints.xz` |
| --- | --- |
| 1, 3, 5, 6, 7, 8, 12, 13 | none |
| 2 | one integer: 10625, or the index of a row and column selection |
| 126 | ten signed multipliers, zigzag coded |
| 127 | a count \(n\), then \(n\) pairs (row key, positive weight) |
| 121 | the mode and the terminal reason; reason 2 also reads one record from `rectangles.xz` |
| 122 | a packed shift (six nibbles, the number of parent steps in each coordinate), then the opcode of the test, which is evaluated on that enclosing dyadic box |

A box is addressed by six heap indices. Index \(a\ge8\) with \(2^t\le a<2^{t+1}\) is the dyadic interval number
\(a-2^t\) at depth \(t\) of \([3/16,1]\); the eight depth-3 intervals are the bins of the coarse grid.

For a record in `rectangles.xz`, increasing indices are coded by their differences minus one, starting from
\(-1\). For \(m\) bins per scale put \(B=2m-1\). A heap address \(p\in[1,B]\) represents bin \(p-d\) at depth
\(d=2^{\lfloor\log_2 p\rfloor}\). Row \(i\), band \(p\) has index \(iB+(p-1)\). Edge \(e\), bands \(p,t\) has
index \(4B+eB^2+(p-1)B+(t-1)\). The first endpoint of edge \(e\) owns band \(p\). Edges are the lexicographic
pairs on vertices 0 through 3.

| Mode | Bins per scale | Slices of the shared edge | Bisection probes per row edge and side | Extra whole-frame passes |
| --- | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 | 0 |
| 10 | 1 | 2 | 0 | 0 |
| 9 | 2 | 1 | 0 | 0 |
| 8 | 2 | 2 | 3 | 0 |
| 7 | 4 | 2 | 4 | 1 |
| 17 | 8 | 4 | 5 | 2 |

The stored certificate uses modes 0, 8 and 9 only.

## Terminal tests

| Opcode | Consequence on the accepted box |
| --- | --- |
| 1, 3, 5, 6, 7, 12 | A geometric test of the cover engine excludes a physical point: the diagonal, the strict edge bound, the distance identity, the mixed Gram identity, the kernel cofactors or the divided rows, respectively. The divided row uses the strict physical gap \(K_{ij}-1>0\). |
| 2 | A physical frame guard fails (hint 10625), or a nonnegative integer combination of the sign-matrix rows is incompatible with the strictly positive kernel vector. The replay recomputes the weights as determinants and checks all four column scores. |
| 13 | The edge intervals conflict with the stabiliser order, so that part of the canonical representative has no physical point. |
| 126 | A signed integer combination of the ten Gram equations has a strict sign on the box. The replay bounds it by an exact expansion in the box coordinates. |
| 127 | A positive integer combination of signed secant rows is strictly positive at all 64 corners of the box, hence on the box, so the six mixed equations have no common zero. |
| 121 | The common-scale distance test below. |
| 8 | Two disjoint transpositions have invertible reflection matrices on the box. Each corresponding odd vector vanishes, so the four cross-edge entries of that partition are equal. This supplies the permutation required by the conjecture. |

For opcodes 126 and 127 the replay also checks that the claim with reversed sign fails. A test evaluated on an
enclosing box (opcode 122) applies to the leaf because the replay checks coordinatewise containment and that
both boxes lie in the same coarse cell, so the same stabiliser order holds. The stored certificate has 14
leaves with opcode 8 and 1,153 leaves evaluated on an enclosing box.

## The common-scale distance test

### A necessary polynomial

Fix \(i,j\), list their complement as \(k,l\), and take
\((a,b,x,u,v)=(s_i,s_j,x_{ij},x_{ik}-x_{jk},x_{il}-x_{jl})\). Permuting coordinates puts the row difference in
the form \(t=(a-x,x-b,u,v)\). For \(V(t)=4\sum t_r^2-(\sum t_r)^2\), the polynomial in the real coordinates is

\[
\begin{aligned}
R={}&ab\big[3a^2+3b^2+2ab-8x(a+b)+8x^2+3u^2+3v^2-2uv\\
&\hspace{40mm}-2(a-b)(u+v)-a-b+3x\big]-x^3.
\end{aligned}
\]

Direct expansion gives \(R=ab[V(t)-a-b+3x]-x^3=ab(D_i+D_j)-F_{ij}\). Thus either strict sign of \(R\) on a box
excludes a physical point. The identity is checked for all six pairs over the rational polynomial ring on the
ten independent entries of \(P\). [Symbolic check](../verifiers/checks/symbolic_identities.py)

The geometry uses integer ticks at denominator \(U=2^{20}\). Before a sign check every lower endpoint is
rounded down and every upper endpoint up to denominator \(2^{16}\). In tick variables the degree-three terms of
\(R\) gain a factor of that denominator relative to the degree-four terms. The tensor multidegree is
\((3,3,3,2,2)\). For degree \(n\), the \(j\)-th Bernstein coefficient of \(t^k\) on \([L,H]\) is

\[
\binom nk^{-1}\sum_{r=\max(0,k+j-n)}^{\min(j,k)}\binom jr\binom{n-j}{k-r}L^{k-r}H^r.
\]

The Python replay computes this formula with integers and a positive global scaling. It groups the \(x\) terms
separately from the \((u,v)\) quadratic for each \((a,b)\) index. The minima or maxima add because their tensor
indices vary independently. Strict agreement of every coefficient sign implies strict agreement throughout the
closed box, including degenerate intervals. The C replay uses hand-expanded cubic controls with trapping
overflow checks. [Python evaluation](../verifiers/hybrid/independent.py) ·
[C evaluation](../verifiers/hybrid/native/engine.c)

### Common scale boxes

The exact diagonal interval for one row follows from its energy \(V(s,x,y,z)=s\). At an upper probe \(r\ge s\),
replacing all four coordinates by their maximum with \(r\) can only contract the pairwise differences, so the
minimum of \(V\) at the probe is at most \(r\). At a lower probe \(r\le s\), decreasing the diagonal alone
increases its distances to the three edges, so the maximum at the probe is at least \(r\). The maximum occurs
at a corner. The minimum is obtained by clamping the three intervals to a common mean satisfying the
four-coordinate mean equation. A lower or upper portion of an incident edge is removed only when these
necessary inequalities fail on the entire portion. All retained endpoints are closed. The stabiliser order, the
scale ratio and the strict trace cut can be applied after a pass.
[Exact extrema](../verifiers/hybrid/extrema.py)

Each of the four scale intervals has \(m\) bins. The \(h\)-th bin has endpoints \(L+\lfloor (H-L)h/m\rfloor\)
and \(L+\lfloor (H-L)(h+1)/m\rfloor\). Equal subdivision endpoints may belong to both neighbours.

For a pair of scale bins \(A,B\) for \(i,j\), each row independently tightens its three incident edges using
its own scale interval. The shared \(x\) belongs to their intersection, intersected again with
\([\max(A_{lo},B_{lo}),\lfloor\sqrt{4 A_{hi}B_{hi}}\rfloor+1]\) in ticks. The other four row edges give
intervals for \(u,v\) by subtraction. A pair rectangle is impossible if the required row or shared edge is
empty, the scale ratio fails, or every one of the \(n\) slices of \(x\) has a strict tensor sign. Different
slices may have different signs. No sign assumption is made on a slice that contains a zero.

The outer test covers one common four-scale tuple. A unary witness rules out one band of one scale. A binary
witness rules out one Cartesian product of bands at the specified pair. Fine four-tuples may also be discarded
by a strict ratio violation or by \(24\sum_i s_{i,hi}\le23\). A distance leaf is accepted precisely when its
frame is impossible (reason 1) or every four-tuple is covered (reason 2). This quantifier permits the rejecting
edge to depend on the four-tuple. The Python replay proves coverage by a bit-set union. The C replay verifies
each supplied rectangle and then searches the six pair tables for a surviving assignment. Both recompute the
actual row bounds of each witness. [Python replay](../verifiers/hybrid/rectangles.py) ·
[C replay](../verifiers/hybrid/native/guided.c)

## Why a completed replay proves the conjecture

The six edge coordinates cover \([3/16,1]^6\). Relabelling reduces the eight-bin grid to 12,496 canonical
cells; the replay enumerates them and requires the stored trees to be exactly one complete binary tree per
cell. Within a canonical cell choose a point that is lexicographically maximal under the cell's stabiliser, so
the first moved coordinate of every stabilising permutation supplies the corresponding weak order. Every
terminal test other than opcode 8 contradicts a necessary property of such a point, and opcode 8 yields the
four equalities directly. Relabelling transports them back to the original matrix.
