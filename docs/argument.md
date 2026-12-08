# From Tran's Gram-matrix statement to the finite cover

The input is the exact Gram statement `OMA.S_arxiv_2609_06553.main` ([Lean statement](../lean/OMAStatements/S_arxiv_2609_06553.lean)). The coordinates below use vertex labels \(0,1,2,3\) and edge order \(01,02,03,12,13,23\). This note derives every necessary condition used by the secant cover, whose replay is the primary verification in this repository ([engine](../verifiers/secant/engine/quotient_cover.c), [replay](../verifiers/secant/replay.py)). The terminal tests of the second, independent certificate are described in [hybrid_certificate.md](hybrid_certificate.md); its frame also uses the trace cut and the pairwise ratio derived below, which the secant cover does not need. The Lean development proves the same reduction formally, from the upstream statement down to box-exclusion conditions ([overview](../lean/README.md)).

## Domain and necessary inequalities

Let \(d_i>0\) come from regularity, \(D=\operatorname{diag}(d_i)\), \(L=4I-\mathbf1\mathbf1^T\), \(K_{ij}=q_{ij}\), \(\phi(q)=(3q-q^3)/2\), and \(H=\phi[K]\). Put \(P=DKD\), \(s_i=P_{ii}=d_i^2\), \(x_{ij}=P_{ij}\) and \(N=PLP=DHD\). For rows \(v,w\), write \(G(v,w)=4v\cdot w-(\sum v)(\sum w)=\sum_{a<b}(v_a-v_b)(w_a-w_b)\). The rows \(r_i=(q_{ik}d_k)_k\) satisfy \(G(r_i,r_j)=H_{ij}\). Hence \(n_i=2(r_i-\overline r_i\mathbf1)\) are unit vectors of Gram matrix \(H\). They span a three-dimensional space. A positive kernel vector \(S\), normalized to sum to one, satisfies \(\sum S_i n_i=0\).

In the C function \(\mathtt{basic}\), the array named \(\mathtt W\) holds \(P\) and \(\mathtt{d[i]}\) holds the **squared** scale \(s_i\). The reflection and divided routines take square roots of those four inputs to recover \(d_i\).

* **Kernel and triangle inequalities.** From \(0=S^THS=(DKS)^TL(DKS)\) and \(\ker L=\mathbb R\mathbf1\), \(d_i(KS)_i=c>0\). If \(Kw=0\), then \(Hw=0\). Rank three gives \(w=tS\), and positivity of \(KS\) gives \(t=0\). The chord between normals equals \(f(e)=e\sqrt{3+e}\) for \(e=q_{ij}-1>0\). The function \(f\) is increasing and \(f(a+b)>f(a)+f(b)\) for positive \(a,b\). The chord triangle inequality yields the strict triangle inequalities on the three increments. In particular \(\lvert q_{ik}-q_{jk}\rvert\le q_{ij}-1\), also for \(k=i,j\).
* **Row minimum.** \(q_{i\ell}\le q_{ij}q_{j\ell}\) follows from the triangle inequality and the positive product of increments for distinct \(i,j,\ell\). At \(\ell=i\) it is strict, at \(\ell=j\) it is equality. Taking positive weighted means in both orders gives \(d_i/d_j<q_{ij}\). Thus \(x_{ij}>\max(s_i,s_j)\).
* **Lower scales.** Set \(y_i=(KS)_i\). The cubic kernel equation says \(\mathbb E_S q_{ik}^3=3y_i\). Strict Jensen gives \(y_i<\sqrt3\). Averaging \((q-1)(2-q)(q+3)=-q^3+7q-6\) gives \(y_i>3/2\), as the off-diagonal terms are strictly positive. Therefore \(\max d/\min d<2/\sqrt3\). For \(M=\max_i d_i\) the corresponding row of \(KD\) lies in \([M,2M)\), using its strict diagonal minimum. For four coordinates in \([l,h]\),
  \[
  4(h-l)^2-G(r,r)=4\sum_k(r_k-l)(h-r_k)+(\sum_k r_k-2(l+h))^2.
  \]
  Use its actual maximum \(h<2M\) to get \(1<4M^2\). Consequently \(\min d>\sqrt3/4\).
* **Upper scales and ellipse.** For \(v=(e_j-e_i)/\sqrt2\), the vectors \(n_i-n_j,n_i+n_j\) are nonzero and orthogonal. Their squared lengths are \((q-1)^2(q+2)\) and \((2-q)(q+1)^2\). The squared projections of \(v\) yield
  \[
  \frac{2(d_i+d_j)^2}{q+2}+\frac{2(d_i-d_j)^2}{2-q}\le 1,
  \qquad q^2+8(s_i+s_j-x_{ij})\le4.
  \]
  Completing the square \(8(s_i+s_j-q d_i d_j)=8(d_j-q d_i/2)^2+2(4-q^2)d_i^2\) gives \(s_i\le1/2\). Therefore \(3/16<s_i\le1/2\) and \(3/16<x_{ij}<1\). The secant cover retains the scale domain and uses the ellipse solely in this derivation.
* **Trace cut (not used by the secant cover).** Subtract two Gram rows and bound \(G(r_i-r_j,r_i-r_j)\le4\sum_k d_k^2(q_{ik}-q_{jk})^2\). Dividing by \((q_{ij}-1)^2>0\) gives \(q_{ij}+2\le4\sum_k s_k\). Some \(H_{ij}\le-1/3\), since otherwise \(0=S^THS>(4\sum S_i^2-1)/3\ge0\). As \(\phi(11/6)=-143/432>-1/3\) and \(\phi\) strictly decreases, some \(q_{ij}>11/6\). Hence \(24\sum s_i>23\).
* **Pairwise ratio (not used by the secant cover).** For \(a=q_{i\ell},b=q_{j\ell},\delta=a-b,e=q_{ij}-1\), the positive-weight cubic row relation also gives \(\mathbb E a^2>5/2\) through \((a-1)(2-a)(3a+5)=4a^2-10-3(a^3-3a)\). The quantity \(A=a^2+ab+b^2-3\) lies in \([0,9]\), and \(\mathbb E\delta A=0\). Thus \(|y_i-y_j|\le e(1-\mathbb E A/9)\). Since \(\mathbb E A=\frac32\mathbb E(a^2+b^2)-\frac12\mathbb E\delta^2-3>9/2-e^2/2\), division by \(y_i>3/2\) gives \(d_i/d_j=y_j/y_i<1+e/3+e^3/27\). Both orders are tested. The bound \(3\max_i s_i<4\min_i s_i\) is the square of the scale ratio from the previous item.

These facts assign every row and every edge to the closed numerical range used in the source. At the actual point \(q_{ij}=x_{ij}/\sqrt{s_i s_j}>1\) because \(x_{ij}>\max(s_i,s_j)\), independently also an upstream hypothesis. In particular the divided-row argument below can cancel its increment even when the containing interval touches one.

## Diagonals and the pointwise tests

For a row with three incident entries \(a=(a_1,a_2,a_3)\), put \(T=\sum a_k,\ U=4\sum a_k^2-T^2,\ B=1+2T,\ V(a)=\sum_{j<k}(a_j-a_k)^2\). Then \(N_{ii}=s_i\) gives \(3s_i^2-Bs_i+U=0\), and
\[
\Delta=B^2-12U=1+4T-16V(a)=(B-6s_i)^2 .
\]
Every \(a_k>s_i\), so \(B-6s_i>1\). The unique physical choice is \(s_i=(B-\sqrt\Delta)/6\), with \(\Delta>1\). Intersecting its box with \([3/16,1/2]\) and capping its upper endpoint by every incident upper bound preserves the physical point. As \(h=\sqrt\Delta\ge1\) on the domain being enclosed, the square-root and division operands have the required sign.

For a row center \(c\), write \(u=a-c,\delta=\Delta(a)-\Delta(c),h_0=\sqrt{\Delta(c)}\). The linear part of \(\delta\) is \(\nabla\Delta(c)\cdot u\), with \(\partial_j\Delta=4-32(3a_j-T)\). The quadratic part is \(-16V(u)\). The identities \(\delta=(h-h_0)(h+h_0)\) and \(\delta-2h_0(h-h_0)=(h-h_0)^2\) give exactly
\[
s(a)-s(c)-\nabla s(c)\cdot u
=\frac{16V(u)+\delta^2/(h+h_0)^2}{12h_0}.
\]
The gradient is \(\partial_j s=2(4a_j-T-s)/h\). This centered enclosure is used only when the entire center calculation proves \(\Delta(c)>1\). Otherwise the direct radical enclosure still applies.

* **Mixed and distance tests.** \(N_{ij}=d_i d_j\phi(q)\) implies \(F_{ij}=x^3+s_i s_j(2N_{ij}-3x)=0\), where \(x=x_{ij}\). The \(L\)-norm of \(P_i-P_j\) equals \(s_i+s_j-2N_{ij}\). Substituting the mixed equation gives \((x-s_i)^2/s_i+(x-s_j)^2/s_j+x(x-s_i)(x-s_j)/(s_i s_j)\). Both positive gaps can be intersected with \([0,\infty)\).
* **Kernel minors.** \(Pz=\mathbf1\) for \(z=D^{-1}S/c>0\). The \(3\times4\) matrix \(A\) with rows \(P_i-P_3,\ i<3\), has rank three from invertibility of \(P\) and the independent coefficient rows \(e_i-e_3\). The vector \(((-1)^k\det A_{\widehat{k}})_k\) spans its kernel. Its coordinates all have the same strict sign. The C test rejects certified signs of both kinds. The alternating-sign convention is correct with columns kept in increasing order.
* **Normal Gram.** \(H_{ij}=1-(q_{ij}-1)^2(q_{ij}+2)/2\). Every row has a negative off-diagonal by \(HS=0\), and some off-diagonal is at most \(-1/3\) as above. Every three normals are independent, otherwise a nonzero kernel vector would have a zero coordinate. For complementary indices \(i,j,k,l\), write \(a=H_{ij}, b=H_{ik}, c=H_{il}\), \(D_0=1-a^2>0,\ u=H_{jk}-ab,\ v=H_{jl}-ac\). The Schur complement of the leading \(ij\) block, multiplied by \(D_0\), has diagonals \(m=D_0(1-b^2)-u^2>0,\ n=D_0(1-c^2)-v^2>0\), and off-diagonal \(z=D_0(H_{kl}-bc)-uv\). Orthogonal projection away from \(n_i,n_j\) sends \(n_k,n_l\) to nonzero opposite multiples from \(\sum S_i n_i=0\). Thus \(z<0\) and \(z^2=mn\).
* **Divided rows.** For \(e=q_{ij}-1\), \(v=(r_i-r_j)/e\) has coordinates \(v_b=d_b t_b\) with \(t_i=-1,t_j=1,\lvert t_b\rvert\le1\). Put \(Z_{hb}=4P_{hb}-\sum_aP_{ha}\). Then \(\sum_b Z_{hb}d_b t_b=d_hG(r_h,v)\). At \(h=i,j\) the right sides are \(d_i e(q+2)/2,-d_j e(q+2)/2\). At the other two indices the divided cubic gives \(d_h t_h(3-q_{hi}^2-q_{hi}q_{hj}-q_{hj}^2)/2\). Moving the known terms and the two matching right-side coefficients gives the implemented four equations in two unknowns. Each scalar intersection and each two-row Cramer step uses a sign-definite denominator, or retains the undivided constraint. Finally \(G(v,v)=q+2\). All four sign and pivot cases preserve endpoints.
* **Reflections.** For each ordered pair followed by the two complementary labels, the implemented \(3\times3\) matrix times \(((d_i-d_j)/2,(q_{ik}-q_{jk})/2,(q_{il}-q_{jl})/2)\) is the vector of three original residual differences divided by \(4,2,2\). The exact polynomial test verifies the identity for every one of the six edge orientations in C. A nonsingular matrix forces those differences to vanish. One nonsingular matrix gives a single relabelling symmetry, and concluding from it would need Tran's symmetric-case theorem. The secant cover instead requires the two complementary reflection matrices to be nonsingular together. The two fixed transpositions then give all four equalities directly. [Lean proof of the identity and of this conclusion](../lean/MorleyTetrahedron/Reflection.lean)

## Derivative rows and the two-endpoint (secant) rows

For derivative rows, \(\Delta\) is concave because \(V\) is a sum of squares of linear forms. In fact the excess above the affine chord at parameter \(t\in[0,1]\) is \(16t(1-t)V(x-c)\). A center with all four discriminants certified above one and a hypothetical physical root have their entire segment in that open domain. The derivative routine leaves its intermediate \(s_i\) free of the physical endpoint bounds. It only restricts radicands along the segment. This distinction allows centers and interior points outside the scale chamber. Error in a center's floating-point inverse never enters the derivative bounds.

With \(Z=PL\), the coefficient of \(dP_{ib}\) in \(dN_{ij}\) is \(Z_{jb}\); the coefficient of \(dP_{jb}\) is \(Z_{ib}\). For an independent edge coordinate \(k\), the diagonal row derivative is \(2Z_{ib}/h_i\) if \(k=ib\), and zero otherwise. The associated off-diagonal has derivative one. Applying the product rule to \(F=x^3+s_i s_j(2N-3x)\) gives the six implemented rows. For an alleged zero \(c+v\), the fundamental theorem of calculus gives \(F(c)+Jv=0\) where each entry of \(J\) lies in its interval over that segment.

The secant cover uses the exact finite difference of the same residual. Denote endpoint matrices by \(X,C\), their mean by \(V=(X+C)/2\), and \(Z=VL\). The identity
\[
G(X_i,X_i)-G(C_i,C_i)=2G(V_i,X_i-C_i)
\]
and the two diagonal equations imply
\[
\tfrac12(h_i(X)+h_i(C))(s_i(X)-s_i(C))=
2\sum_{b\ne i} Z_{ib}(X_{ib}-C_{ib}).
\]
Here \(1-2Z_{ii}\) equals the mean radical exactly. The physical bounds may be applied to \(X\) alone. The center \(C\) uses the direct smaller radical after a strict discriminant test. No condition on intermediate diagonals occurs in this identity.

Write \(\bar p=(s_i(X)s_j(X)+s_i(C)s_j(C))/2\), \(u=X_{ij},v=C_{ij}\). Using \(\delta N=G(X_i-C_i,V_j)+G(V_i,X_j-C_j)\) and \(\delta p=V_{ii}\delta s_j+V_{jj}\delta s_i\) gives
\[
\delta F=(u-v)(u^2+uv+v^2-3\bar p)
+\big(N(X)+N(C)-3(u+v)/2\big)\delta p+2\bar p\,\delta N.
\]
These coefficients match the secant header, including the two separate means. The ordinary Jacobian at the center is used only to propose preconditioning coefficients and to obtain \(F(c)\).

In both forms \(F(c)+Jv=0\) is a necessary relation. Any fixed dyadic matrix \(B\) gives \(BF(c)+(BJ)v=0\). Accuracy and invertibility of \(B\) play no role. Each scalar row encloses the right side after moving the other five coordinates, intersects against the diagonal product, and divides only when the denominator is bounded away from zero. Negation handles negative pivots and endpoint signs select the correct quotient extrema. Induction over the 18 scalar updates proves that the final box contains every surviving candidate. A failed model evaluation leaves the original box available for subdivision.

## Orbit, stopping and machine arithmetic

The initial grid divides \([3/16,1]^6\) into \(8^6\) closed boxes with dyadic endpoints. Independent unrestricted enumeration partitions them into 12,496 orbits of the 24 vertex permutations. For each chosen maximal bin vector, a hypothetical point has a lexicographically maximal relabeling under the *stabilizer of that bin*. For any stabilizing permutation with first moved position \(i\), this point has \(x_i\ge x_{\pi(i)}\). The corresponding mask intersects these weak inequalities with the current box. This establishes every imposed order simultaneously, including ties. No continuous edge comparison is inferred from a nonstabilizing permutation.

Burnside's lemma gives the same total in closed form. On the six unordered edges the identity has six cycles, the six transpositions and three double transpositions each have four, and the eight three-cycles and six four-cycles each have two. Thus \((8^6+9\cdot8^4+14\cdot8^2)/24=12{,}496\).

The contraction contains every point meeting the necessary conditions. Each internal split is strictly inside the chosen positive-width interval and both children include the splitting point. A terminal depth or unit-width leaf is counted as unresolved. A budget exhaustion is counted separately. Both counts are zero in the replay. For every adaptive coarse cell the number of nodes plus one equals twice the number of terminal leaves, as required for a complete binary tree.

The dyadic unit is \(2^{-20}\). Addition and sign-aware subtraction are exact integer endpoint operations. Multiplication takes extrema of the four corner products, rounds down/up, and squaring uses zero as the lower bound when its argument spans zero. Positive reciprocal and signed ratio calls use certified denominator signs. Integer quotient truncation in C implements floor and ceiling when adjusted by the sign of the remainder for a positive denominator. The fixed square root brackets the integer radicand by adjacent squares. All floating-point work that affects a proof inequality merely chooses a fixed dyadic preconditioner. The one other use, seeding integer square root, is followed by exact adjacent-square correction. The independent arithmetic and traversal use signed 128-bit products with checked 64-bit narrowing and a purely integer square root. The original machine arithmetic is also run with Clang traps. Exact coverage is established for the specific enumerated domains. [Checked arithmetic](../verifiers/secant/engine/checked_dyadic.h) · [Independent traversal](../verifiers/secant/engine/audit_exports.c) · [Rational and boundary checks](../verifiers/checks/rational_checks.py)

Specifically, with tick size \(1/U\) and integer denominator endpoints \(0<l\le h\), the direct quotient of numerator interval \([a,b]\) has integer lower bound \(\lfloor Ua/(a<0\,?\,l:h)\rfloor\) and upper bound \(\lceil Ub/(b<0\,?\,h:l)\rceil\). A negative divisor interval is first negated together with the numerator. The reciprocal-based interval uses \([\lfloor U^2/h\rfloor,\lceil U^2/l\rceil]\) followed by outward multiplication. Every use of the asymmetric integer scaling helper has a nonnegative multiplier. The physical lower bound on \(s_i\) and the positive radical lower bounds justify its reciprocal calls. The cut at \(p_{\min}<1/1024\) merely skips a division, while a verified product mismatch can still exclude the point.

The first differing position of a stabilizer permutation maps to a strictly larger index, so its bit shift fits a six-bit order mask. In the derivative and secant routines an index of the form \(u+v-i\) is evaluated only on the incident branch of the conditional operator. All six off-diagonals are initialized before diagonal reconstruction, each row's own diagonal is assigned before it is read, and all four row calculations precede the mixed equations. Edge \(5-e\) is the unique disjoint edge in the fixed order. The finite array lengths, three passes, depth, and budget give bounded loop counters. Preconditioner coefficients are cast only after finite normalization in the widened engine; every accepted coefficient has magnitude at most \(U\).

Suppose an admissible \(K\) has no permutation for which the three required cross equalities hold together. Choose its bin representative and a stabilizer-maximal point. Every algebraic or geometric exclusion above contradicts a necessary property of this point. Each theorem-based exit gives a permutation satisfying the conjunction. A surviving point must therefore descend to an unresolved leaf. The complete traversal counts zero such leaves. Consequently every admissible \(K\) satisfies the pinned existential conclusion.
