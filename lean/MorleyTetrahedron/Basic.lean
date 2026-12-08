import MorleyTetrahedron.Divided

/-! Executable interval predicates: mixed, distance and kernel-minor tests.
The real identities use Tran's Gram formulation and @Air-crypto's positive-kernel normalisation. -/

section

namespace OMA.Morley.Basic
open Matrix OMA.S_arxiv_2609_06553 OMA.Morley.Dyadic OMA.MorleySecant

abbrev IMatrix := Fin 4 → Fin 4 → I
abbrev IEdges := Fin 6 → I
abbrev IScales := Fin 4 → I

def allSix (f : Fin 6 → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5

private theorem allSix_of_true {f : Fin 6 → Bool} (h : ∀ e, f e = true) : allSix f = true := by
  simp [allSix, h]

def sumSix (v : IEdges) : I :=
  add (add (add (add (add (v 0) (v 1)) (v 2)) (v 3)) (v 4)) (v 5)

private theorem mem_sumSix {v : IEdges} {x : Fin 6 → ℝ} (h : ∀ e, Mem (v e) (x e)) :
    Mem (sumSix v) (∑ e, x e) := by
  rw [Fin.sum_univ_six]
  exact mem_add (mem_add (mem_add (mem_add (mem_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)

def positiveGap (x s : I) : I :=
  let g := sub x s
  ⟨max g.lo 0, g.hi⟩

def gapSquare (a : I) : I :=
  if a.lo ≤ a.hi then sq a
  else divInt ⟨min (a.lo*a.lo) (a.hi*a.hi), max (a.lo*a.lo) (a.hi*a.hi)⟩ U

private theorem mem_gapSquare {a : I} {x : ℝ} (ha : Mem a x) :
    Mem (gapSquare a) (x^2) := by
  have h : a.lo ≤ a.hi := Int.cast_le.mp (ha.1.trans ha.2)
  simpa only [gapSquare, if_pos h] using mem_sq ha

private theorem mem_gap {x s : I} {u v : ℝ} (hx : Mem x u) (hs : Mem s v) (hv : v ≤ u) :
    Mem (positiveGap x s) (u-v) := by
  have hg := mem_sub hx hs
  refine ⟨?_, hg.2⟩
  change ((max (sub x s).lo 0 : ℤ) : ℝ) ≤ (u-v)*U
  rw [Int.cast_max, Int.cast_zero]
  exact max_le hg.1 (mul_nonneg (sub_nonneg.mpr hv) (by norm_num [U]))

def angleSquare (x a b : I) : I :=
  let t := mul a b
  if 0 < t.lo then divPositive (sq x) t else ⟨U, 4*U⟩

def domainOK (q2 : I) : Bool := decide (q2.lo < 4*U ∧ U < q2.hi)
def angleBox (q2 : I) : I := sqrt (inter q2 ⟨U, 4*U⟩)

private theorem mem_angleRange {q : ℝ} (h : 1 < q ∧ q < 2) :
    Mem ⟨U, 4*U⟩ (q^2) := by
  have hl : 1 < q^2 := by nlinarith only [h.1, sq_nonneg (q-1)]
  have hh : q^2 < 4 := by nlinarith only [mul_pos (sub_pos.mpr h.2) (by linarith only [h.1] : 0 < 2+q)]
  have hp : (0 : ℝ) < U := by norm_num [U]
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right hl.le hp.le,
    by simpa using mul_le_mul_of_nonneg_right hh.le hp.le⟩

theorem domain_sound {a : I} {q : ℝ} (hm : Mem a (q^2)) (h : 1 < q ∧ q < 2) :
    domainOK a = true := by
  have h1 : 1 < q^2 := by nlinarith only [h.1, sq_nonneg (q-1)]
  have h4 : q^2 < 4 := by nlinarith only [mul_pos (sub_pos.mpr h.2) (by linarith only [h.1] : 0 < 2+q)]
  have hp : (0 : ℝ) < U := by norm_num [U]
  apply decide_eq_true
  constructor
  · exact_mod_cast hm.1.trans_lt (mul_lt_mul_of_pos_right h4 hp)
  · exact_mod_cast (show (U : ℝ) < a.hi by
      simpa only [one_mul] using (mul_lt_mul_of_pos_right h1 hp).trans_le hm.2)

theorem mem_angleBox {a : I} {q : ℝ} (hm : Mem a (q^2)) (h : 1 < q ∧ q < 2) :
    Mem (angleBox a) q :=
  mem_rootWitness (mem_inter hm (mem_angleRange h)) (zero_lt_one.trans h.1).le (sqrt_ok _)

theorem mem_angleSquare {x a b : I} {di dj q : ℝ}
    (hx : Mem x (di*q*dj)) (ha : Mem a (di^2)) (hb : Mem b (dj^2))
    (hi : 0 < di) (hj : 0 < dj) (hq : 1 < q ∧ q < 2) :
    Mem (angleSquare x a b) (q^2) := by
  by_cases h : 0 < (mul a b).lo
  · simp only [angleSquare, if_pos h]
    have hm := mem_divPositive (mem_sq hx) (mem_mul ha hb) h
    have e : (di*q*dj)^2 / (di^2*dj^2) = q^2 := by
      field_simp [hi.ne', hj.ne']
    rwa [e] at hm
  · simpa only [angleSquare, if_neg h] using mem_angleRange hq

def rowNorm (v : Fin 4 → I) : I :=
  sumSix fun e => sq (sub (v (left e)) (v (right e)))

def rowGram (u v : Fin 4 → I) : I :=
  sumSix fun e => mul (sub (u (left e)) (u (right e))) (sub (v (left e)) (v (right e)))

theorem mem_rowNorm {v : Fin 4 → I} {y : Fin 4 → ℝ} (hv : ∀ i, Mem (v i) (y i)) :
    Mem (rowNorm v) (G y y) := by
  rw [gram_pairs]
  apply mem_sumSix
  intro e
  simpa only [pow_two] using mem_sq (mem_sub (hv (left e)) (hv (right e)))

theorem mem_rowGram {u v : Fin 4 → I} {x y : Fin 4 → ℝ}
    (hu : ∀ i, Mem (u i) (x i)) (hv : ∀ i, Mem (v i) (y i)) : Mem (rowGram u v) (G x y) := by
  rw [gram_pairs]
  exact mem_sumSix fun e => mem_mul (mem_sub (hu (left e)) (hu (right e)))
    (mem_sub (hv (left e)) (hv (right e)))

def distanceRhs (x a b : I) : I :=
  let A := positiveGap x a
  let B := positiveGap x b
  add (add (divPositive (gapSquare A) a) (divPositive (gapSquare B) b))
    (divPositive (mul x (mul A B)) (mul a b))

def distanceOK (P : IMatrix) (s : IScales) (i j : Fin 4) : Bool :=
  if 0 < (s i).lo ∧ 0 < (s j).lo ∧ 0 < (mul (s i) (s j)).lo then
    !disjoint (rowNorm (fun k => sub (P i k) (P j k))) (distanceRhs (P i j) (s i) (s j))
  else true

def mixedOK (P : IMatrix) (s : IScales) (i j : Fin 4) : Bool :=
  let t := mul (s i) (s j)
  let x := P i j
  !disjoint (mul x (sub (scale 3 t) (sq x))) (scale 2 (mul t (rowGram (P i) (P j))))

private theorem agree {a b : I} {x : ℝ} (ha : Mem a x) (hb : Mem b x) :
    (!disjoint a b) = true := by rw [not_disjoint ha hb]; rfl

theorem distance_sound {P : IMatrix} {s : IScales} {X : FaceMatrix} (i j : Fin 4)
    (hP : ∀ i k, Mem (P i k) (X i k)) (hs : ∀ k, Mem (s k) (X k k))
    (hd : Diag X) (hf : F X i j = 0) (hi : 0 < X i i) (hj : 0 < X j j)
    (hA : X i i ≤ X i j) (hB : X j j ≤ X i j) : distanceOK P s i j = true := by
  unfold distanceOK
  split
  · rename_i h
    have hx := hP i j
    have ha := mem_gap hx (hs i) hA
    have hb := mem_gap hx (hs j) hB
    apply agree (mem_rowNorm (fun k => mem_sub (hP i k) (hP j k)))
    rw [distance hd i j hf hi.ne' hj.ne']
    unfold distanceRhs
    rw [mul_assoc (X i j)]
    exact mem_add (mem_add (mem_divPositive (mem_gapSquare ha) (hs i) h.1)
      (mem_divPositive (mem_gapSquare hb) (hs j) h.2.1))
      (mem_divPositive (mem_mul hx (mem_mul ha hb)) (mem_mul (hs i) (hs j)) h.2.2)
  · rfl

theorem mixed_sound {P : IMatrix} {s : IScales} {X : FaceMatrix} (i j : Fin 4)
    (hP : ∀ i k, Mem (P i k) (X i k)) (hs : ∀ k, Mem (s k) (X k k))
    (hf : F X i j = 0) : mixedOK P s i j = true := by
  let t := X i i * X j j
  have ht := mem_mul (hs i) (hs j)
  have hx := hP i j
  have eq : X i j * (3*t-X i j^2) = 2*(t*G (X i) (X j)) := by
    change X i j^3 + t*(2*G (X i) (X j)-3*X i j) = 0 at hf
    linarith only [hf]
  unfold mixedOK
  apply agree (mem_mul hx (mem_sub (mem_scale 3 ht) (mem_sq hx)))
  change Mem _ (X i j * (3*t-X i j^2))
  rw [eq]
  exact mem_scale 2 (mem_mul ht (mem_rowGram (hP i) (hP j)))

abbrev IRows := Fin 3 → Fin 4 → I

def rowsI (P : IMatrix) : IRows := fun i k => sub (P i.castSucc k) (P 3 k)

noncomputable def rowsReal (X : FaceMatrix) : Signs.Rows := fun i k => X i.castSucc k - X 3 k

private def detTerm (r : IRows) (a b c : Fin 4) : I :=
  mul (r 0 a) (sub (mul (r 1 b) (r 2 c)) (mul (r 1 c) (r 2 b)))

def minorI (r : IRows) (a b c : Fin 4) : I :=
  add (add (detTerm r a b c) (detTerm r b c a)) (detTerm r c a b)

def cofI (r : IRows) : Fin 4 → I :=
  ![minorI r 1 2 3, neg (minorI r 0 2 3), minorI r 0 1 3, neg (minorI r 0 1 2)]

private theorem mem_detTerm {v : IRows} {r : Signs.Rows} (hr : ∀ i k, Mem (v i k) (r i k))
    (a b c : Fin 4) : Mem (detTerm v a b c) (r 0 a * (r 1 b*r 2 c - r 1 c*r 2 b)) :=
  mem_mul (hr 0 a) (mem_sub (mem_mul (hr 1 b) (hr 2 c)) (mem_mul (hr 1 c) (hr 2 b)))

theorem mem_minorI {v : IRows} {r : Signs.Rows} (hr : ∀ i k, Mem (v i k) (r i k))
    (a b c : Fin 4) : Mem (minorI v a b c) (Signs.minor3 r a b c) := by
  have eq : Signs.minor3 r a b c =
      r 0 a * (r 1 b*r 2 c - r 1 c*r 2 b) + r 0 b * (r 1 c*r 2 a-r 1 a*r 2 c) +
        r 0 c * (r 1 a*r 2 b-r 1 b*r 2 a) := by unfold Signs.minor3; ring
  rw [eq]
  exact mem_add (mem_add (mem_detTerm hr a b c) (mem_detTerm hr b c a)) (mem_detTerm hr c a b)

theorem mem_cofI {v : IRows} {r : Signs.Rows} (hr : ∀ i k, Mem (v i k) (r i k))
    (j : Fin 4) : Mem (cofI v j) (Signs.cof r j) := by
  fin_cases j
  · exact mem_minorI hr 1 2 3
  · exact mem_neg (mem_minorI hr 0 2 3)
  · exact mem_minorI hr 0 1 3
  · exact mem_neg (mem_minorI hr 0 1 2)

def cofactorOK (v : Fin 4 → I) : Bool :=
  decide (¬ ((∃ i, 0 < (v i).lo) ∧ ∃ j, (v j).hi < 0))

def kernelOK (P : IMatrix) : Bool := cofactorOK (cofI (rowsI P))

theorem kernel_sound {P : IMatrix} {X : FaceMatrix} (hP : ∀ i k, Mem (P i k) (X i k))
    (z : Fin 4 → ℝ) (hz : ∀ k, 0 < z k)
    (hr : ∀ i, ∑ k, rowsReal X i k * z k = 0) : kernelOK P = true := by
  have hm (i : Fin 4) : Mem (cofI (rowsI P) i) (Signs.cof (rowsReal X) i) :=
    mem_cofI (fun a k => mem_sub (hP a.castSucc k) (hP 3 k)) i
  apply decide_eq_true
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hp : 0 < Signs.cof (rowsReal X) i * U := (Int.cast_pos.mpr hi).trans_le (hm i).1
  have hn : Signs.cof (rowsReal X) j * U < 0 := (hm j).2.trans_lt (Int.cast_lt_zero.mpr hj)
  linarith only [mul_neg_of_pos_of_neg hp hn,
    mul_nonneg (Signs.same_sign (rowsReal X) z hz hr i j) (mul_self_nonneg (U : ℝ))]

theorem physical_kernel {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d) :
    (∀ k, 0 < S k / d k) ∧ ∀ i, ∑ k, rowsReal (scaled K d) i k * (S k/d k) = 0 := by
  refine ⟨fun k => div_pos (p.weights k) (p.scales k), ?_⟩
  have rowsum (i : Fin 4) : (∑ k, scaled K d i k * (S k / d k)) = d i * (K.mulVec S) i := by
    change _ = d i * ∑ k, K i k * S k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [scaled_apply]
    calc d i*K i k*d k*(S k/d k) = (d i*K i k)*((S k/d k)*d k) := by ring
         _ = _ := by rw [div_mul_cancel₀ _ (p.scales k).ne']; ring
  have hc := scale_eq_of_kernel K p.symm S d p.gram p.kernel
  intro i
  simp only [rowsReal, sub_mul, Finset.sum_sub_distrib, rowsum]
  exact sub_eq_zero.mpr ((hc i.castSucc).trans (hc 3).symm)

def squareAt (P : IMatrix) (s : IScales) (e : Fin 6) : I :=
  angleSquare (P (left e) (right e)) (s (left e)) (s (right e))

def refineAngles (P : IMatrix) (q : IEdges) (s : IScales) (e : Fin 6) : I :=
  inter (q e) (angleBox (squareAt P s e))

def equationsOK (P : IMatrix) (s : IScales) (e : Fin 6) : Bool :=
  distanceOK P s (left e) (right e) && mixedOK P s (left e) (right e)

def basicOK (P : IMatrix) (s : IScales) : Bool :=
  allSix (fun e => domainOK (squareAt P s e)) && allSix (equationsOK P s) && kernelOK P

structure Encloses (P : IMatrix) (q : IEdges) (s : IScales) (K : FaceMatrix) (d : Fin 4 → ℝ) :
    Prop where
  matrix : ∀ i k, Mem (P i k) (scaled K d i k)
  angles : ∀ e, Mem (q e) (K (left e) (right e))
  scales : ∀ k, Mem (s k) (d k^2)

private theorem edge_distinct (e : Fin 6) : left e ≠ right e := by fin_cases e <;> decide

theorem mem_squareAt {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d)
    {P : IMatrix} {s : IScales} (hP : ∀ i j, Mem (P i j) (scaled K d i j))
    (hs : ∀ i, Mem (s i) (d i^2)) (e : Fin 6) :
    Mem (squareAt P s e) (K (left e) (right e)^2) := by
  apply mem_angleSquare _ (hs _) (hs _) (p.scales _) (p.scales _) (p.edges _ _ (edge_distinct e))
  rw [← scaled_apply]
  exact hP _ _

theorem basic_preserves {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d)
    {P : IMatrix} {q : IEdges} {s : IScales} (h : Encloses P q s K d) :
    basicOK P s = true ∧ ∀ e, Mem (refineAngles P q s e) (K (left e) (right e)) := by
  let X := scaled K d
  have hs (k : Fin 4) : Mem (s k) (X k k) := by
    change Mem _ (scaled K d k k)
    rw [scaled_diag p.diag]
    exact h.scales k
  have hp (k : Fin 4) : 0 < X k k := by
    change 0 < scaled K d k k
    rw [scaled_diag p.diag]
    exact sq_pos_of_pos (p.scales k)
  have hedge (e : Fin 6) := p.edges _ _ (edge_distinct e)
  have hq := mem_squareAt p h.matrix h.scales
  obtain ⟨hd, hF⟩ := physical_equations p.symm p.diag (show GramEq K d from p.gram)
  constructor
  · unfold basicOK
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr ⟨allSix_of_true (fun e => domain_sound (hq e) (hedge e)), ?_⟩, ?_⟩
    · apply allSix_of_true
      intro e
      let i := left e
      let j := right e
      have gap := physical_diagonal_min p i j (edge_distinct e)
      have g : X i i ≤ X i j ∧ X j j ≤ X i j := by
        change scaled K d i i ≤ scaled K d i j ∧ scaled K d j j ≤ scaled K d i j
        rw [scaled_diag p.diag, scaled_diag p.diag, scaled_apply]
        exact ⟨gap.1.le, gap.2.le⟩
      exact Bool.and_eq_true_iff.mpr ⟨distance_sound i j h.matrix hs hd (hF i j)
        (hp i) (hp j) g.1 g.2, mixed_sound i j h.matrix hs (hF i j)⟩
    · obtain ⟨hz, hr⟩ := physical_kernel p
      exact kernel_sound h.matrix _ hz hr
  · intro e
    exact mem_inter (h.angles e) (mem_angleBox (hq e) (hedge e))

theorem basic_of_matrix_scales {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d)
    {P : IMatrix} {s : IScales} (hP : ∀ i j, Mem (P i j) (scaled K d i j))
    (hs : ∀ i, Mem (s i) (d i^2)) : basicOK P s = true := by
  let q : IEdges := fun e => angleBox (squareAt P s e)
  have hq (e : Fin 6) : Mem (q e) (K (left e) (right e)) :=
    mem_angleBox (mem_squareAt p hP hs e) (p.edges _ _ (edge_distinct e))
  exact (basic_preserves p (q := q) ⟨hP, hq, hs⟩).1

end OMA.Morley.Basic
end
