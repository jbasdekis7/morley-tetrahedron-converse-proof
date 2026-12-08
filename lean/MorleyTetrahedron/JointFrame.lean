import MorleyTetrahedron.Joint

/-! Joint frame with the normal-Gram trace bounds, and the coarse diagonal screen.
Uses @Air-crypto's scale normalisation and @kenja-b's triangle estimates. -/

section
namespace OMA.Morley.JointFrame
open Matrix OMA.S_arxiv_2609_06553 OMA.MorleySecant

variable {K : FaceMatrix} {S d : Fin 4 → ℝ}

private theorem row_zero (p : PhysicalData K S d) (i : Fin 4) :
    ∑ j, (3*K i j-K i j^3)/2 * S j = 0 := congrFun p.kernel i

theorem row_large (p : PhysicalData K S d) (i : Fin 4) :
    ∃ j, i ≠ j ∧ 3 < K i j^2 := by
  by_contra! hn
  have non (j : Fin 4) : 0 ≤ (3*K i j-K i j^3)/2 * S j := by
    by_cases h : i = j
    · subst j
      simpa [p.diag] using (p.weights i).le
    · have hq := (p.edges i j h).1
      have ht := mul_nonneg (show 0 ≤ K i j by linarith) (sub_nonneg.mpr (hn j h))
      exact mul_nonneg (by linarith only [ht]) (p.weights j).le
  have pos : 0 < ∑ j, (3*K i j-K i j^3)/2 * S j :=
    Finset.sum_pos' (fun j _ => non j) ⟨i, Finset.mem_univ _, by simpa [p.diag] using p.weights i⟩
  rw [row_zero p i] at pos
  exact lt_irrefl _ pos

theorem exists_large_edge (p : PhysicalData K S d) :
    ∃ i j, i ≠ j ∧ 11/6 < K i j := by
  by_contra! hn
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ S Finset.univ_nonempty
  let f := fun j : Fin 4 => if j = i then S i else -(S i)/3
  have hf : ∑ j, f j = 0 := by
    fin_cases i <;> simp [f, Fin.sum_univ_four] <;> ring
  have lt (j : Fin 4) (hj : i ≠ j) : f j < (3*K i j-K i j^3)/2 * S j := by
    have q := (p.edges i j hj).1
    have hc : 0 ≤ K i j^2 + (11/6)*K i j + 13/36 := by nlinarith only [q, sq_nonneg (K i j)]
    have h : -(1/3 : ℝ) < (3*K i j-K i j^3)/2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hn i j hj)) hc]
    dsimp only [f]
    rw [if_neg hj.symm]
    exact lt_of_le_of_lt (by linarith only [hi j (Finset.mem_univ j)])
      (mul_lt_mul_of_pos_right h (p.weights j))
  obtain ⟨j, hj⟩ := exists_ne i
  have strict : ∑ j, f j < ∑ j, (3*K i j-K i j^3)/2 * S j := by
    apply Finset.sum_lt_sum
    · intro k _
      by_cases h : i = k
      · subst k
        norm_num [f, p.diag]
      · exact (lt k h).le
    · exact ⟨j, Finset.mem_univ _, lt j hj.symm⟩
  rw [hf, row_zero p i] at strict
  exact lt_irrefl _ strict

theorem trace_pair (p : PhysicalData K S d) (i j : Fin 4) (hij : i ≠ j) :
    K i j + 2 ≤ 4 * ∑ b, d b^2 := by
  let v := fun b => d b * t K i j b
  have hq := (p.edges i j hij).1
  have he : G v v = K i j + 2 := by
    rw [gram_pairs]
    simpa only [pow_two, v] using divided_norm p.symm p.diag p.gram i j hq.ne'
  have bound (b : Fin 4) : (v b)^2 ≤ d b^2 := by
    have hb := divided_bounds p.symm p.diag
      (fun a c k h₁ h₂ => (strict_triangle p.symm p.diag p.edges p.psd a c k h₁ h₂).le)
      i j hij hq b
    have hs : (t K i j b)^2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ t K i j b + 1 by linarith only [hb.1])]
    simpa only [v, mul_pow, mul_one] using mul_le_mul_of_nonneg_left hs (sq_nonneg (d b))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => bound b)
  simp only [G, ← sq] at he
  linarith only [he, hsum, sq_nonneg (∑ b, v b)]

theorem trace_strict (p : PhysicalData K S d) : 23 < 24 * ∑ i, d i^2 := by
  obtain ⟨i, j, hij, hj⟩ := exists_large_edge p
  linarith only [trace_pair p i j hij, hj]

end OMA.Morley.JointFrame
end

section
namespace OMA.Morley.JointFrame
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553
open SecantBounds (Edges Heights Boxes)

inductive Reason where
  | diagonal | ratio | trace | domain (e : Fin 6) | ellipse (e : Fin 6) | row (i : Fin 4)
  deriving DecidableEq

structure Data where
  P : Boxes
  s : Heights
  q2 : Edges

structure Encloses (f : Data) (K : FaceMatrix) (d : Fin 4 → ℝ) : Prop where
  matrix : SecantBounds.Contains f.P (scaled K d)
  squares : ∀ i, Mem (f.s i) (d i^2)
  angles : ∀ e, Mem (f.q2 e) (K (left e) (right e)^2)

def maxLo (s : Heights) : ℤ :=
  max 0 (max (max (s 0).lo (s 1).lo) (max (s 2).lo (s 3).lo))

def minHi (s : Heights) : ℤ :=
  min U (min (min (s 0).hi (s 1).hi) (min (s 2).hi (s 3).hi))

def ratioOK (a b : ℤ) : Bool := decide (3*a < 4*b)
def scaleRange (a b : ℤ) : I := ⟨3*a/4, ceilDiv (4*b) 3⟩

def traceOK (s : Heights) : Bool :=
  decide (23*U < 24*((s 0).hi+(s 1).hi+(s 2).hi+(s 3).hi))

def clipped (x a b : I) : I := inter (Basic.angleSquare x a b) ⟨U,4*U⟩

def edgeGuard (x : Edges) (s : Heights) (q : Edges) (e : Fin 6) : Option Reason :=
  if Basic.domainOK (q e) then
    if 4*U < (q e).lo + 8*((s (left e)).lo+(s (right e)).lo-(x e).hi) then some (.ellipse e)
    else none
  else some (.domain e)

def rowOK (q : Edges) (i : Fin 4) : Bool :=
  decide (∃ e : Fin 6, (left e = i ∨ right e = i) ∧ 3*U < (q e).hi)

private def tab {n : ℕ} {α : Type} (f : Fin n → α) : Fin n → α :=
  let v := Vector.ofFn f
  fun i => v[i.val]

private theorem tab_apply {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) : tab f i = f i := by
  simp [tab]

def fromRows (x : Edges) (r : Heights) : Except Reason Data :=
  let a := maxLo r
  let b := minHi r
  if ratioOK a b then
    let w := scaleRange a b
    let s := tab fun i => inter (r i) w
    if traceOK s then
      let q := tab fun e => clipped (x e) (s (left e)) (s (right e))
      match (List.finRange 6).findSome? (edgeGuard x s q) with
      | some why => .error why
      | none => match (List.finRange 4).find? (fun i => !rowOK q i) with
        | some i => .error (.row i)
        | none => .ok ⟨SecantBounds.assemble x s,s,q⟩
    else .error .trace
  else .error .ratio

def diagonals (x : Edges) : Option Heights :=
  (Vector.ofFnM (fun i : Fin 4 => (Row.diagonal (Frame.rowBox x i) Frame.sharpBounds).map Prod.fst)).map
    fun v i => v[i.val]

def build (x : Edges) : Except Reason Data :=
  match diagonals x with
  | none => .error .diagonal
  | some r => fromRows x r

private theorem up : (0 : ℝ) < U := by norm_num [U]

private theorem max_lt_real (s : Heights) {y : ℝ} (h0 : 0 < y) (h : ∀ i, ((s i).lo : ℝ) < y) :
    (maxLo s : ℝ) < y := by
  simp only [maxLo, Int.cast_max, Int.cast_zero, max_lt_iff]
  exact ⟨h0,⟨h 0,h 1⟩,h 2,h 3⟩

private theorem lt_min_real (s : Heights) {y : ℝ} (hu : y < U) (h : ∀ i, y < ((s i).hi : ℝ)) :
    y < (minHi s : ℝ) := by
  simp only [minHi, Int.cast_min, lt_min_iff]
  exact ⟨hu,⟨h 0,h 1⟩,h 2,h 3⟩

variable {K : FaceMatrix} {S d : Fin 4 → ℝ}

private theorem tick_ratio (p : PhysicalData K S d) (i j : Fin 4) :
    3*(d i^2*U) < 4*(d j^2*U) := by
  simpa only [mul_assoc] using mul_lt_mul_of_pos_right (physical_global_ratio_sq p i j) up

private theorem tick_upper (p : PhysicalData K S d) (i : Fin 4) : d i^2*U ≤ U := by
  have h : d i^2 ≤ 1 := by linarith only [(physical_square_bounds p i).2]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h up.le

private theorem max_bound (p : PhysicalData K S d) {r : Heights} (hs : ∀ i, Mem (r i) (d i^2)) (i : Fin 4) :
    (maxLo r : ℝ) < 4*(d i^2*U)/3 := by
  apply max_lt_real r (div_pos (mul_pos (by norm_num) (mul_pos (sq_pos_of_pos (p.scales i)) up)) (by norm_num))
  intro j
  linarith only [(hs j).1, tick_ratio p j i]

private theorem min_bound (p : PhysicalData K S d) {r : Heights} (hs : ∀ i, Mem (r i) (d i^2)) (i : Fin 4) :
    3*(d i^2*U)/4 < (minHi r : ℝ) := by
  apply lt_min_real r (by linarith only [tick_upper p i,up])
  intro j
  linarith only [(hs j).2, tick_ratio p i j]

theorem ratio_sound (p : PhysicalData K S d) {r : Heights} (hs : ∀ i, Mem (r i) (d i^2)) :
    ratioOK (maxLo r) (minHi r) = true := by
  have h : 3*(maxLo r : ℝ)/4 < (minHi r : ℝ) := by
    apply lt_min_real r
    · linarith only [max_bound p hs 0, tick_upper p 0]
    · intro j
      linarith only [max_bound p hs j, (hs j).2]
  apply decide_eq_true
  exact_mod_cast (show 3*(maxLo r : ℝ) < 4*(minHi r : ℝ) by linarith only [h])

theorem tighten_sound (p : PhysicalData K S d) {r : Heights} (hs : ∀ i, Mem (r i) (d i^2)) (i : Fin 4) :
    Mem (inter (r i) (scaleRange (maxLo r) (minHi r))) (d i^2) := by
  apply mem_inter (hs i)
  let a := maxLo r
  let b := minHi r
  have hl : (4 : ℝ)*((3*a/4 : ℤ) : ℝ) ≤ 3*(a : ℝ) := by
    exact_mod_cast (show 4*(3*a/4) ≤ 3*a by omega)
  have hh : 4*(b : ℝ) ≤ 3*((ceilDiv (4*b) 3 : ℤ) : ℝ) := by
    exact_mod_cast (show 4*b ≤ 3*ceilDiv (4*b) 3 by unfold ceilDiv; omega)
  change ((3*a/4 : ℤ) : ℝ) ≤ d i^2*U ∧ d i^2*U ≤ (ceilDiv (4*b) 3 : ℝ)
  constructor
  · linarith only [hl,max_bound p hs i]
  · linarith only [hh,min_bound p hs i]

theorem trace_sound (p : PhysicalData K S d) {s : Heights} (hs : ∀ i, Mem (s i) (d i^2)) :
    traceOK s = true := by
  have h := mul_lt_mul_of_pos_right (trace_strict p) up
  simp only [Fin.sum_univ_four, mul_assoc, add_mul] at h
  apply decide_eq_true
  exact_mod_cast (show 23*(U : ℝ) < 24*(((s 0).hi : ℝ)+(s 1).hi+(s 2).hi+(s 3).hi) by
    linarith only [h,(hs 0).2,(hs 1).2,(hs 2).2,(hs 3).2])

theorem mem_clipped {x a b : I} {u v q : ℝ} (hx : Mem x (u*q*v)) (ha : Mem a (u^2))
    (hb : Mem b (v^2)) (hu : 0 < u) (hv : 0 < v) (hq : 1 < q ∧ q < 2) : Mem (clipped x a b) (q^2) := by
  apply mem_inter (Basic.mem_angleSquare hx ha hb hu hv hq)
  have hl := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1) hq.1
  have hh := mul_self_lt_mul_self (zero_lt_one.trans hq.1).le hq.2
  change (U : ℝ) ≤ q^2*U ∧ q^2*U ≤ ((4*U : ℤ) : ℝ)
  push_cast
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ q^2 by linarith) up.le,
    mul_le_mul_of_nonneg_right (by linarith) up.le⟩

theorem edge_sound (p : PhysicalData K S d) {x : Edges} {s : Heights} {q : Edges}
    (hx : ∀ e, Mem (x e) (edge (scaled K d) e)) (hs : ∀ i, Mem (s i) (d i^2))
    (hq : ∀ e, Mem (q e) (K (left e) (right e)^2)) (e : Fin 6) : edgeGuard x s q e = none := by
  let i := left e
  let j := right e
  have hne : i ≠ j := (SecantBounds.slot_order e).1.ne
  have he := mul_le_mul_of_nonneg_right (physical_ellipse p i j hne) up.le
  have xx : d i*K i j*d j*U ≤ ((x e).hi : ℝ) := by simpa only [edge, scaled_apply, i, j] using (hx e).2
  have hqlo : ((q e).lo : ℝ) ≤ K i j^2 * U := (hq e).1
  have hl : (q e).lo + 8*((s i).lo+(s j).lo-(x e).hi) ≤ 4*U := by
    exact_mod_cast (show ((q e).lo : ℝ) + 8*(((s i).lo : ℝ)+(s j).lo-(x e).hi) ≤ 4*(U : ℝ) by
      linarith only [he,xx,hqlo,(hs i).1,(hs j).1])
  dsimp only [i,j] at hl
  simp only [edgeGuard, Basic.domain_sound (hq e) (p.edges i j hne), if_true, if_neg (not_lt.mpr hl)]

theorem row_sound (p : PhysicalData K S d) {q : Edges}
    (hq : ∀ e, Mem (q e) (K (left e) (right e)^2)) (i : Fin 4) : rowOK q i = true := by
  obtain ⟨j,hij,h⟩ := row_large p i
  have side : ∀ a b : Fin 4, a ≠ b →
      (left (SecantBounds.slot a b) = a ∧ right (SecantBounds.slot a b) = b) ∨
      (left (SecantBounds.slot a b) = b ∧ right (SecantBounds.slot a b) = a) := by decide
  let e := SecantBounds.slot i j
  have hh : 3*(U : ℝ) < K i j^2*U := mul_lt_mul_of_pos_right h up
  have hm := (hq e).2
  apply decide_eq_true
  refine ⟨e,?_⟩
  rcases side i j hij with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · refine ⟨Or.inl ha,?_⟩
    change K (left (SecantBounds.slot i j)) (right (SecantBounds.slot i j))^2*U ≤ _ at hm
    rw [ha,hb] at hm
    exact_mod_cast hh.trans_le hm
  · refine ⟨Or.inr hb,?_⟩
    change K (left (SecantBounds.slot i j)) (right (SecantBounds.slot i j))^2*U ≤ _ at hm
    rw [ha,hb,transpose_entry p.symm i j] at hm
    exact_mod_cast hh.trans_le hm

theorem fromRows_sound (p : PhysicalData K S d) {x : Edges} {r : Heights}
    (hx : ∀ e, Mem (x e) (edge (scaled K d) e)) (hr : ∀ i, Mem (r i) (d i^2)) :
    ∃ f, fromRows x r = .ok f ∧ Encloses f K d := by
  let s := tab fun i => inter (r i) (scaleRange (maxLo r) (minHi r))
  have hs (i : Fin 4) : Mem (s i) (d i^2) := by simpa only [s, tab_apply] using tighten_sound p hr i
  let q := tab fun e => clipped (x e) (s (left e)) (s (right e))
  have hq (e : Fin 6) : Mem (q e) (K (left e) (right e)^2) := by
    simp only [q,tab_apply]
    apply mem_clipped _ (hs _) (hs _) (p.scales _) (p.scales _) (p.edges _ _ (SecantBounds.slot_order e).1.ne)
    simpa only [edge,scaled_apply] using hx e
  have eg : (List.finRange 6).findSome? (edgeGuard x s q) = none :=
    List.findSome?_eq_none_iff.mpr fun e _ => edge_sound p hx hs hq e
  have rg : (List.finRange 4).find? (fun i => !rowOK q i) = none := by
    simp [row_sound p hq]
  refine ⟨⟨SecantBounds.assemble x s,s,q⟩,?_,?_,hs,hq⟩
  · have ht := trace_sound p hs
    dsimp only [s] at ht
    dsimp only [q,s] at eg rg
    simp only [fromRows,ratio_sound p hr,ht,if_true,eg,rg]
    rfl
  · exact SecantBounds.assemble_mem (scaled_symm p.symm d) hx (fun i => by simpa only [scaled_diag p.diag] using hs i)

theorem diagonals_sound (p : PhysicalData K S d) {x : Edges}
    (hx : ∀ e, Mem (x e) (edge (scaled K d) e)) :
    ∃ r, diagonals x = some r ∧ ∀ i, Mem (r i) (d i^2) := by
  have hg := (physical_equations p.symm p.diag (show GramEq K d from p.gram)).1
  have hm (i j : Fin 4) (h : i ≠ j) : scaled K d i i < scaled K d i j := by
    rw [scaled_diag p.diag,scaled_apply]
    exact (physical_diagonal_min p i j h).1
  have hb (i : Fin 4) : Mem Frame.sharpBounds (scaled K d i i) := by
    rw [scaled_diag p.diag,Frame.mem_sharpBounds]
    exact ⟨(physical_square_bounds p i).1.le,(physical_square_bounds p i).2⟩
  have hr (i : Fin 4) := Row.physical_diagonal i (Frame.rowBox_mem (scaled_symm p.symm d) hx i) (hg i) (hm i) (hb i)
  choose r he hs _ using hr
  let s := fun i => (r i).1
  have ht : (fun i : Fin 4 => (Row.diagonal (Frame.rowBox x i) Frame.sharpBounds).map Prod.fst) =
      (fun i => (pure (s i) : Option I)) := by funext i; rw [he i]; rfl
  refine ⟨s,?_,fun i => by simpa only [s,scaled_diag p.diag] using hs i⟩
  rw [diagonals,ht,Vector.ofFnM_pure]
  change some (fun i : Fin 4 => (Vector.ofFn s)[i.val]) = some s
  exact congrArg some (funext fun i => by simp)

theorem build_sound (p : PhysicalData K S d) {x : Edges}
    (hx : ∀ e, Mem (x e) (edge (scaled K d) e)) :
    ∃ f, build x = .ok f ∧ Encloses f K d := by
  obtain ⟨r,he,hr⟩ := diagonals_sound p hx
  simpa only [build,he] using fromRows_sound p hx hr

theorem excludes (p : PhysicalData K S d) {x : Edges} {why : Reason} (he : build x = .error why) :
    ¬ ∀ e, Mem (x e) (edge (scaled K d) e) := by
  intro hx
  obtain ⟨f,hf,_⟩ := build_sound p hx
  rw [he] at hf
  contradiction

end OMA.Morley.JointFrame
end

section
namespace OMA.Morley.Coarse
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553

abbrev Cell := Fin 6 → Fin 8
abbrev Triple := Fin 3 → Fin 8

def bins (a b c : Fin 8) : Row.Box := ![Orbit.binBox a, Orbit.binBox b, Orbit.binBox c]

def direct (a b c : Fin 8) : Option (I × I) := Row.diagonal (bins a b c) Frame.sharpBounds

def incident (v : Cell) (i : Fin 4) : Triple :=
  fun k => v (SecantBounds.slot i (i.succAbove k))

def mask : ℕ :=
  0x70303030383ffff030303010101e1ff030301010000c0f103010100000080e003010000000080c083010000000080c0ffe1c080808083c3fffff1e0c0c0c3e3

def rejects (a b c : Fin 8) : Bool := mask.testBit (64*a.val + 8*b.val + c.val)

def rowRejects (v : Cell) (i : Fin 4) : Bool :=
  let b := incident v i
  rejects (b 0) (b 1) (b 2)

def cellRejects (v : Cell) : Bool := [0,1,2,3].any (rowRejects v)

def MaskExact : Prop := ∀ a b c, rejects a b c = (direct a b c).isNone

theorem physical_row {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d)
    (i : Fin 4) (b : Triple)
    (hx : ∀ k, Mem (Orbit.binBox (b k)) (others (scaled K d) i k)) :
    ∃ r, direct (b 0) (b 1) (b 2) = some r ∧ Mem r.1 (d i ^ 2) ∧
      Mem r.2 (h (scaled K d) i) ∧ U ≤ r.2.lo := by
  have hb : Mem Frame.sharpBounds (scaled K d i i) := by
    rw [scaled_diag p.diag, Frame.mem_sharpBounds]
    exact ⟨(physical_square_bounds p i).1.le, (physical_square_bounds p i).2⟩
  have hm (j : Fin 4) (hne : i ≠ j) : scaled K d i i < scaled K d i j := by
    rw [scaled_diag p.diag, scaled_apply]
    exact (physical_diagonal_min p i j hne).1
  have hg := (physical_equations p.symm p.diag (show GramEq K d from p.gram)).1 i
  have hx' : Row.BoxMem (bins (b 0) (b 1) (b 2)) (others (scaled K d) i) := by
    intro k
    fin_cases k <;> exact hx _
  obtain ⟨r,he,hs,hh⟩ := Row.physical_diagonal i hx' hg hm hb
  exact ⟨r,he,by simpa only [scaled_diag p.diag] using hs,hh,Row.diagonal_root_lower he⟩

theorem incident_mem {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d)
    {v : Cell} (hx : ∀ e, Mem (Orbit.binBox (v e)) (edge (scaled K d) e)) (i : Fin 4) :
    ∀ k, Mem (Orbit.binBox (incident v i k)) (others (scaled K d) i k) :=
  Frame.rowBox_mem (scaled_symm p.symm d) hx i

theorem row_allows (hm : MaskExact) {K : FaceMatrix} {S d : Fin 4 → ℝ}
    (p : PhysicalData K S d) (i : Fin 4) (b : Triple)
    (hx : ∀ k, Mem (Orbit.binBox (b k)) (others (scaled K d) i k)) :
    rejects (b 0) (b 1) (b 2) = false := by
  obtain ⟨r,he,_⟩ := physical_row p i b hx
  rw [hm, he]
  rfl

theorem cell_allows (hm : MaskExact) {K : FaceMatrix} {S d : Fin 4 → ℝ}
    (p : PhysicalData K S d) {v : Cell}
    (hx : ∀ e, Mem (Orbit.binBox (v e)) (edge (scaled K d) e)) : cellRejects v = false := by
  apply List.any_eq_false.mpr
  intro i _
  have h := row_allows hm p i (incident v i) (incident_mem p hx i)
  simp only [rowRejects, h, Bool.false_eq_true, not_false_eq_true]

private theorem coordinate_eq (K : FaceMatrix) (d : Fin 4 → ℝ) (e : Fin 6) :
    Orbit.coordinates K d e = edge (scaled K d) e := by
  have ends : ∀ u, Orbit.ends u = (left u, right u) := by decide
  simp only [Orbit.coordinates, ends, edge, scaled_apply]

theorem goal_of_mask (hm : MaskExact) {v : Cell} (hit : cellRejects v = true) : Orbit.CellGoal v := by
  intro K S d p _ hx
  have hc := cell_allows hm p (fun e => coordinate_eq K d e ▸ hx e)
  rw [hit] at hc
  contradiction

end OMA.Morley.Coarse
end

section
namespace OMA.Morley.Coarse.Table

def words : Array ℕ := #[
  0, 0, 0, 0, 0x8e686d0000011003c30000, 0x9666454a23a10007830000,
  0x9dfcc5d75250d9ae030000, 0x99a625519d712800030000, 0xa32b2df2c430efba430000, 0xa830be475790f454c30000, 0x85befd0000012800030000, 0x92e6c10000012800030000,
  0x9ef8c576fa312aeac30000, 0x9875b90000012800030000, 0xa62b2db295b12cf2430000, 0xad1106258f51157c030c56, 0x9742ed0000012800034ba6, 0xa91d89b84a7157ddc32bc9,
  0xb1cf163d457129e1435d46, 0xb66d9a8832813499c38708, 0x711a0d0000012800031eea, 0x858d310000012800036f87, 0x9742ed0000019000038a48, 0x9066f9000001280003d504,
  0xa3025d24bd21900003b347, 0xadf72dd58d9157aa43d2ac, 0x917a850000012800040c96, 0xa809294f2441900003d1af, 0xb490da0665c1636983dc4a, 0xbaeee669f88155b1c407d9,
  0x8b74c50000012800048849, 0xa6f2f93552619000044964, 0xb748020b30b18dc5843191, 0xbf550e7f26416b31845ee7, 0xc3a1e2c32121780f448f7d, 0,
  0x6ab6f10000012800047860, 0x855b510000019000042e9a, 0x7d85e10000012800043a6c, 0x9716e50000019000049c30, 0xa6f2f9355261de76049303, 0x83fc210000012800048029,
  0xa0c2c1000001900004cc76, 0xb1a9a596e681bd2744ade5, 0xbbc412240b318e41c4df63, 0, 0xa1ba6d00000190000511ac, 0xb64919b665a1d66a44d6a6,
  0xc1e59e4e6e219fc2c4e908, 0xc7d70aa787719925851111, 0, 0x9c5541000001900005a665, 0xb548cda2fd41f8000551b4, 0xc46d9e52a481c9a1054290,
  0xcbf5fabad841afb1456bfb, 0xd00002f983a1be0745a2df, 0, 0, 0x63eb85000001900005d62f, 0,
  0x7ffc010000019000053580, 0x96ead1000001f800057ffd, 0, 0x900aad000001900005ca15, 0xa6cb19000001f80005aea7, 0xb548cda2fd42000005a29d,
  0, 0x95b4d9000001900006137e, 0xaf9a15039981f80005cc26, 0xbf3241ef6b41f1fdc5b5f9, 0xc89e7e689f81cf73c5e27b, 0,
  0, 0xb07ced0d0af1f8000619fd, 0xc37fda0998f2000005e69e, 0xce5e628e9571e03e45ffd0, 0xd3f65adff4d1df22462511, 0,
  0, 0xab8ec1000001f80006b5e1, 0xc290f5f9651200000663d7, 0xd0bfaa9262c20000065cb6, 0xd7da12f1d3d1f681c68315, 0xdbac2b2c4412000006bf1d,
  0, 0, 0, 0, 0, 0x7a6065000001f8000686a6,
  0, 0, 0x923115000001f80006848c, 0xa6a32d0000020000069f70, 0, 0,
  0xa06fdd000001f800070944, 0xb524113aa7c2000006c204, 0xc290f5f96512000006ba08, 0, 0, 0xa58aa5000001f800072b72,
  0xbd486d7fbff2000006d666, 0xcbd5563a5c72000006c8d3, 0xd4b272a64dc2000006f19d, 0, 0, 0xa25eb9000001f800079339,
  0xbe1af58633220000072a4d, 0xcfe002513de2000006ffbd, 0xda20e2c8fcf20000071ed5, 0xdf6d8b145af200000741ce, 0, 0,
  0, 0xb98981519d72000007c8aa, 0xceff66430c220000077e7c, 0xdc61aecc7af20000077e7e, 0xe31f07251062000007a268, 0xe6c15f5c0722000007e2bc]

end OMA.Morley.Coarse.Table
end

section
namespace OMA.Morley.Coarse.Table
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553

def rank (a b c : ℕ) : ℕ :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  let mid := a + b + c - lo - hi
  hi*(hi+1)*(hi+2)/6 + mid*(mid+1)/2 + lo

def lookup (a b c : Fin 8) : Option (I × I) :=
  let n := words[rank a.val b.val c.val]?.getD 0
  let field := fun k : ℕ => ((n >>> k) &&& 0x3fffff : ℕ)
  if n = 0 then none else some (⟨field 0,field 22⟩,⟨field 44,field 66⟩)

theorem all_fin8 {p : Fin 8 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4)
    (h5 : p 5) (h6 : p 6) (h7 : p 7) : ∀ a, p a := by
  intro a
  fin_cases a <;> assumption

set_option maxRecDepth 8192 in
theorem exact_table_0 : ∀ b c, lookup 0 b c = direct 0 b c := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_table_1 : ∀ b c, lookup 1 b c = direct 1 b c := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_table_2 : ∀ b c, lookup 2 b c = direct 2 b c := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_table_3 : ∀ b c, lookup 3 b c = direct 3 b c := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_table_4 : ∀ b c, lookup 4 b c = direct 4 b c := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_table_5 : ∀ b c, lookup 5 b c = direct 5 b c := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_table_6 : ∀ b c, lookup 6 b c = direct 6 b c := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_table_7 : ∀ b c, lookup 7 b c = direct 7 b c := by decide +kernel

theorem exact_table : ∀ a b c, lookup a b c = direct a b c :=
  all_fin8 (p := fun a => ∀ b c, lookup a b c = direct a b c)
    exact_table_0 exact_table_1 exact_table_2 exact_table_3 exact_table_4 exact_table_5 exact_table_6 exact_table_7

set_option maxRecDepth 8192 in
theorem mask_exact : MaskExact := by
  have eq : ∀ a b c, rejects a b c = (lookup a b c).isNone := by decide +kernel
  intro a b c
  rw [← exact_table]
  exact eq a b c

def rowAt (v : Cell) (i : Fin 4) : Option (I × I) :=
  let b := incident v i
  lookup (b 0) (b 1) (b 2)

theorem cell_goal {v : Cell} (hit : cellRejects v = true) : Orbit.CellGoal v :=
  goal_of_mask mask_exact hit

end OMA.Morley.Coarse.Table
end

section
namespace OMA.Morley.Coarse.Mask
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553

set_option maxRecDepth 8192 in
theorem exact_row_0 : ∀ b c, rejects 0 b c = (direct 0 b c).isNone := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_row_1 : ∀ b c, rejects 1 b c = (direct 1 b c).isNone := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_row_2 : ∀ b c, rejects 2 b c = (direct 2 b c).isNone := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_row_3 : ∀ b c, rejects 3 b c = (direct 3 b c).isNone := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_row_4 : ∀ b c, rejects 4 b c = (direct 4 b c).isNone := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_row_5 : ∀ b c, rejects 5 b c = (direct 5 b c).isNone := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_row_6 : ∀ b c, rejects 6 b c = (direct 6 b c).isNone := by decide +kernel
set_option maxRecDepth 8192 in
theorem exact_row_7 : ∀ b c, rejects 7 b c = (direct 7 b c).isNone := by decide +kernel

theorem exact_table : MaskExact :=
  Coarse.Table.all_fin8 (p := fun a => ∀ b c, rejects a b c = (direct a b c).isNone)
    exact_row_0 exact_row_1 exact_row_2 exact_row_3 exact_row_4 exact_row_5 exact_row_6 exact_row_7

theorem row_allows {K : FaceMatrix} {S d : Fin 4 → ℝ}
    (p : PhysicalData K S d) (i : Fin 4) (b : Coarse.Triple)
    (hx : ∀ k, Mem (Orbit.binBox (b k)) (others (scaled K d) i k)) :
    rejects (b 0) (b 1) (b 2) = false := Coarse.row_allows exact_table p i b hx

theorem cell_allows {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d) {v : Cell}
    (hx : ∀ e, Mem (Orbit.binBox (v e)) (edge (scaled K d) e)) : cellRejects v = false :=
  Coarse.cell_allows exact_table p hx

theorem cell_goal {v : Cell} (hit : cellRejects v = true) : Orbit.CellGoal v :=
  goal_of_mask exact_table hit

end OMA.Morley.Coarse.Mask
end

section
namespace OMA.Morley.Coarse.Table
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553

def gridEdges (v : Cell) : SecantBounds.Edges := fun e => Orbit.binBox (v e)

theorem rowAt_eq_diagonal (v : Cell) (i : Fin 4) :
    rowAt v i = Row.diagonal (Frame.rowBox (gridEdges v) i) Frame.sharpBounds := by
  let b := incident v i
  have he : bins (b 0) (b 1) (b 2) = Frame.rowBox (gridEdges v) i := by
    funext k
    fin_cases k <;> rfl
  exact (exact_table (b 0) (b 1) (b 2)).trans (congrArg (fun a => Row.diagonal a Frame.sharpBounds) he)

end OMA.Morley.Coarse.Table
end

section
namespace OMA.Morley.JointFrame
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553

def cached (v : Coarse.Cell) : Except Reason Data :=
  match Vector.ofFnM (fun i : Fin 4 => (Coarse.Table.rowAt v i).map Prod.fst) with
  | none => .error .diagonal
  | some r => fromRows (Coarse.Table.gridEdges v) fun i => r[i.val]

theorem cached_eq (v : Coarse.Cell) : cached v = build (Coarse.Table.gridEdges v) := by
  have he := funext fun i => congrArg (Option.map Prod.fst) (Coarse.Table.rowAt_eq_diagonal v i)
  rw [cached,he,build,diagonals]
  cases Vector.ofFnM (fun i : Fin 4 =>
    (Row.diagonal (Frame.rowBox (Coarse.Table.gridEdges v) i) Frame.sharpBounds).map Prod.fst) <;> rfl

theorem cached_sound {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d) (v : Coarse.Cell)
    (hx : ∀ e, Mem (Coarse.Table.gridEdges v e) (edge (scaled K d) e)) :
    ∃ f, cached v = .ok f ∧ Encloses f K d := by
  rw [cached_eq]
  exact build_sound p hx

end OMA.Morley.JointFrame
end
