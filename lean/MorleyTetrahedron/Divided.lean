import MorleyTetrahedron.SecantBounds

/-! Short-edge (divided-row) test. The increment triangle inequality it uses follows
@kenja-b's note #454383 and is proved in `OMA.Morley.strict_triangle`. -/

section

namespace OMA.Morley.Divided
open OMA.Morley.Dyadic

structure Row (α : Type) where
  a : α
  b : α
  rhs : α

abbrev Bounds := I × I

def Inside (p : Bounds) (x y : ℝ) : Prop := Mem p.1 x ∧ Mem p.2 y

def Models (r : Row I) (s : Row ℝ) : Prop :=
  Mem r.a s.a ∧ Mem r.b s.b ∧ Mem r.rhs s.rhs

def Solves (r : Row ℝ) (x y : ℝ) : Prop := r.a*x + r.b*y = r.rhs

def checked (a : I) : Option I := if a.hi < a.lo then none else some a

theorem checked_some {a : I} {x : ℝ} (hx : Mem a x) : checked a = some a := by
  have h : a.lo ≤ a.hi := Int.cast_le.mp (hx.1.trans hx.2)
  simp [checked, not_lt_of_ge h]

def clipQuot (old num den : I) : Option I := checked (inter old (divSigned num den))

private theorem sign_ne_zero {a : I} {x : ℝ} (hx : Mem a x)
    (h : 0 < a.lo ∨ a.hi < 0) : x ≠ 0 := by
  intro he
  subst x
  change (a.lo : ℝ) ≤ 0 * (U : ℝ) ∧ 0 * (U : ℝ) ≤ (a.hi : ℝ) at hx
  rw [zero_mul] at hx
  rcases h with h | h
  · exact (not_lt_of_ge hx.1) (Int.cast_pos.mpr h)
  · exact (not_lt_of_ge hx.2) (Int.cast_lt_zero.mpr h)

theorem clipQuot_some {old num den : I} {x n d : ℝ} (hx : Mem old x)
    (hn : Mem num n) (hd : Mem den d) (hs : 0 < den.lo ∨ den.hi < 0)
    (he : n = d*x) : ∃ a, clipQuot old num den = some a ∧ Mem a x := by
  have eq : n / d = x := (div_eq_iff (sign_ne_zero hd hs)).2 (he.trans (mul_comm d x))
  have h := mem_divSigned hn hd hs
  rw [eq] at h
  exact ⟨_, checked_some (mem_inter hx h), mem_inter hx h⟩

def coordinate (a old residual : I) : Option I :=
  if disjoint residual (mul a old) then none
  else if 0 < a.lo ∨ a.hi < 0 then clipQuot old residual a else some old

theorem coordinate_some {a old r : I} {c x : ℝ} (hc : Mem a c)
    (hx : Mem old x) (hr : Mem r (c*x)) :
    ∃ v, coordinate a old r = some v ∧ Mem v x := by
  unfold coordinate
  rw [not_disjoint hr (mem_mul hc hx)]
  by_cases h : 0 < a.lo ∨ a.hi < 0
  · simpa only [Bool.false_eq_true, if_false, if_pos h] using
      clipQuot_some hx hr hc h rfl
  · exact ⟨old, by simp [h], hx⟩

def gauss (r : Row I) (p : Bounds) : Option Bounds := do
  let x ← coordinate r.a p.1 (sub r.rhs (mul r.b p.2))
  let y ← coordinate r.b p.2 (sub r.rhs (mul r.a x))
  return (x, y)

theorem gauss_some {r : Row I} {s : Row ℝ} {p : Bounds} {x y : ℝ}
    (hm : Models r s) (he : Solves s x y) (hp : Inside p x y) :
    ∃ v, gauss r p = some v ∧ Inside v x y := by
  change s.a*x + s.b*y = s.rhs at he
  have hr := mem_sub hm.2.2 (mem_mul hm.2.1 hp.2)
  rw [show s.rhs - s.b*y = s.a*x by linarith only [he]] at hr
  obtain ⟨u, hu, ux⟩ := coordinate_some hm.1 hp.1 hr
  have hr' := mem_sub hm.2.2 (mem_mul hm.1 ux)
  rw [show s.rhs - s.a*x = s.b*y by linarith only [he]] at hr'
  obtain ⟨v, hv, vy⟩ := coordinate_some hm.2.1 hp.2 hr'
  exact ⟨(u,v), by simp [gauss, hu, hv], ux, vy⟩

def det (a b c d : I) : I := sub (mul a d) (mul c b)

theorem mem_det {a b c d : I} {u v w z : ℝ} (ha : Mem a u) (hb : Mem b v)
    (hc : Mem c w) (hd : Mem d z) : Mem (det a b c d) (u*z-w*v) :=
  mem_sub (mem_mul ha hd) (mem_mul hc hb)

def cramer (r s : Row I) (p : Bounds) : Option Bounds :=
  let den := det r.a r.b s.a s.b
  if 0 < den.lo ∨ den.hi < 0 then do
    let x ← clipQuot p.1 (det r.rhs r.b s.rhs s.b) den
    let y ← clipQuot p.2 (det r.a r.rhs s.a s.rhs) den
    return (x, y)
  else some p

theorem cramer_some {r s : Row I} {u v : Row ℝ} {p : Bounds} {x y : ℝ}
    (hu : Models r u) (hv : Models s v) (hx : Solves u x y) (hy : Solves v x y)
    (hp : Inside p x y) : ∃ w, cramer r s p = some w ∧ Inside w x y := by
  let den := det r.a r.b s.a s.b
  by_cases hs : 0 < den.lo ∨ den.hi < 0
  · have hd := mem_det hu.1 hu.2.1 hv.1 hv.2.1
    have hn := mem_det hu.2.2 hu.2.1 hv.2.2 hv.2.1
    have hm := mem_det hu.1 hu.2.2 hv.1 hv.2.2
    change u.a*x + u.b*y = u.rhs at hx
    change v.a*x + v.b*y = v.rhs at hy
    obtain ⟨a, ha, ax⟩ := clipQuot_some hp.1 hn hd hs (by rw [← hx, ← hy]; ring)
    obtain ⟨b, hb, by'⟩ := clipQuot_some hp.2 hm hd hs (by rw [← hx, ← hy]; ring)
    exact ⟨(a,b), by simp [cramer, den, hs, ha, hb], ax, by'⟩
  · exact ⟨p, by simpa only [cramer] using (if_neg hs), hp⟩

def sweep {α : Type} (step : α → Bounds → Option Bounds) :
    List α → Bounds → Option Bounds
  | [], p => some p
  | a :: rest, p => (step a p).bind (sweep step rest)

theorem sweep_some {α : Type} (step : α → Bounds → Option Bounds) {x y : ℝ}
    (hs : ∀ a p, Inside p x y → ∃ v, step a p = some v ∧ Inside v x y)
    (items : List α) (p : Bounds) (hp : Inside p x y) :
    ∃ v, sweep step items p = some v ∧ Inside v x y := by
  induction items generalizing p with
  | nil => exact ⟨p, rfl, hp⟩
  | cons a rest ih =>
    obtain ⟨v, hv, hv'⟩ := hs a p hp
    simpa only [sweep, hv, Option.bind_some] using ih v hv'

def pairs : List (Fin 4 × Fin 4) := [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def fourRows (r : Fin 4 → Row I) (p : Bounds) : Option Bounds := do
  let v ← sweep (fun h => gauss (r h)) [0,1,2,3] p
  sweep (fun h => cramer (r h.1) (r h.2)) pairs v

theorem fourRows_some {r : Fin 4 → Row I} {s : Fin 4 → Row ℝ} {p : Bounds} {x y : ℝ}
    (hm : ∀ h, Models (r h) (s h)) (he : ∀ h, Solves (s h) x y) (hp : Inside p x y) :
    ∃ v, fourRows r p = some v ∧ Inside v x y := by
  obtain ⟨v, hv, hv'⟩ := sweep_some (fun h => gauss (r h))
    (fun h _ hh => gauss_some (hm h) (he h) hh) [0,1,2,3] p hp
  simpa [fourRows, hv] using
    sweep_some (fun h : Fin 4 × Fin 4 => cramer (r h.1) (r h.2))
      (fun h _ hh => cramer_some (hm h.1) (hm h.2) (he h.1) (he h.2) hh) pairs v hv'

end OMA.Morley.Divided
end

section

namespace OMA.Morley.Divided
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553 Matrix

abbrev Boxes := Fin 4 → I
abbrev BoxMatrix := Fin 4 → Boxes

def tab4 {α : Type} (f : Fin 4 → α) : Fin 4 → α := ![f 0, f 1, f 2, f 3]

@[simp] theorem tab4_apply {α : Type} (f : Fin 4 → α) (a : Fin 4) : tab4 f a = f a := by
  fin_cases a <;> rfl

structure Frame where
  i : Fin 4
  j : Fin 4
  k : Fin 4
  l : Fin 4

def frame (e : Fin 6) : Frame := ⟨left e, right e, left e.rev, right e.rev⟩

theorem frame_distinct : ∀ e : Fin 6,
    let f := frame e
    f.i ≠ f.j ∧ f.i ≠ f.k ∧ f.i ≠ f.l ∧ f.j ≠ f.k ∧ f.j ≠ f.l ∧ f.k ≠ f.l := by decide

theorem frame_covers : ∀ (e : Fin 6) (a : Fin 4),
    let f := frame e
    a = f.i ∨ a = f.j ∨ a = f.k ∨ a = f.l := by decide

theorem frame_sum (e : Fin 6) (v : Fin 4 → ℝ) :
    ∑ a, v a = v (frame e).i + v (frame e).j + v (frame e).k + v (frame e).l := by
  rw [Fin.sum_univ_four]
  fin_cases e <;> norm_num [frame, OMA.MorleySecant.left, OMA.MorleySecant.right, Fin.rev, Fin.lt_def, Fin.ext_iff] <;> ring

def slot (a b : Fin 4) : Fin 6 :=
  let i := min a b
  let j := max a b
  if i = 0 then (if j = 1 then 0 else if j = 2 then 1 else 2)
  else if i = 1 then (if j = 2 then 3 else 4) else 5

theorem slot_spec : ∀ a b : Fin 4, a ≠ b →
    (left (slot a b) = a ∧ right (slot a b) = b) ∨
    (left (slot a b) = b ∧ right (slot a b) = a) := by decide

def kBox (q : Fin 6 → I) (a b : Fin 4) : I := if a = b then scalar 1 else q (slot a b)

theorem kBox_mem {K : FaceMatrix} (hs : Kᵀ = K) (hd : ∀ i, K i i = 1) {q : Fin 6 → I}
    (hq : ∀ e, Mem (q e) (K (left e) (right e))) (a b : Fin 4) : Mem (kBox q a b) (K a b) := by
  by_cases h : a = b
  · subst b
    simpa [kBox, hd] using mem_scalar 1
  rw [kBox, if_neg h]
  have symm : K b a = K a b := congrFun (congrFun hs a) b
  rcases slot_spec a b h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simpa only [h₁,h₂] using hq (slot a b)
  · simpa only [h₁,h₂,symm] using hq (slot a b)

def zBox (P : BoxMatrix) (h b : Fin 4) : I :=
  let term := fun a : Fin 3 => sub (P h b) (P h (b.succAbove a))
  add (add (term 0) (term 1)) (term 2)

theorem zBox_mem {P : FaceMatrix} {B : BoxMatrix} (hp : ∀ h b, Mem (B h b) (P h b))
    (h b : Fin 4) : Mem (zBox B h b) (Z P h b) := by
  have hz : Z P h b = ((P h b - P h (b.succAbove 0)) + (P h b - P h (b.succAbove 1))) +
      (P h b - P h (b.succAbove 2)) := by
    rw [Z, Fin.sum_univ_succAbove (P h) b, Fin.sum_univ_three]
    ring
  rw [hz]
  exact mem_add (mem_add (mem_sub (hp _ _) (hp _ _)) (mem_sub (hp _ _) (hp _ _)))
    (mem_sub (hp _ _) (hp _ _))

def unitBox : I := ⟨-U, U⟩

theorem unitBox_mem {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) : Mem unitBox x := by
  have hu : (0 : ℝ) ≤ U := Int.cast_nonneg (by decide : 0 ≤ U)
  exact ⟨by simpa [unitBox] using mul_le_mul_of_nonneg_right hx.1 hu,
    by simpa [unitBox] using mul_le_mul_of_nonneg_right hx.2 hu⟩

def cubicBox (p r : I) : I :=
  divInt (sub (scalar 3) (add (add (sq p) (mul p r)) (sq r))) 2

theorem cubicBox_mem {p r : I} {x y : ℝ} (hx : Mem p x) (hy : Mem r y) :
    Mem (cubicBox p r) (dividedCoeff x y) := by
  have h : Mem (scalar 3) (3 : ℝ) := by simpa using mem_scalar 3
  have he := mem_divInt (mem_sub h (mem_add (mem_add (mem_sq hx) (mem_mul hx hy)) (mem_sq hy)))
    2 (by decide)
  rw [show dividedCoeff x y = (3 - (x^2 + x*y + y^2))/2 by unfold dividedCoeff; ring]
  simpa only [cubicBox, Int.cast_ofNat] using he

def wBox (q : I) : I := divInt (mul (sub q (scalar 1)) (add q (scalar 2))) 2

theorem wBox_mem {q : I} {r : ℝ} (hq : Mem q r) : Mem (wBox q) ((r-1)*(r+2)/2) := by
  have h₁ : Mem (scalar 1) (1 : ℝ) := by simpa using mem_scalar 1
  have h₂ : Mem (scalar 2) (2 : ℝ) := by simpa using mem_scalar 2
  simpa only [wBox, Int.cast_ofNat] using mem_divInt (mem_mul (mem_sub hq h₁) (mem_add hq h₂)) 2 (by decide)

def column {α : Type} (times minus cub : α → α → α) (K Z : Fin 4 → Fin 4 → α)
    (d : Fin 4 → α) (f : Frame) (h b : Fin 4) : α :=
  let base := times (Z h b) (d b)
  if h = b then minus base (times (d h) (cub (K h f.i) (K h f.j))) else base

def rhs {α : Type} (times plus minus : α → α → α) (Z : Fin 4 → Fin 4 → α)
    (d : Fin 4 → α) (w : α) (f : Frame) (h : Fin 4) : α :=
  let base := minus (times (Z h f.i) (d f.i)) (times (Z h f.j) (d f.j))
  if h = f.i then plus base (times (d f.i) w)
  else if h = f.j then minus base (times (d f.j) w) else base

def makeRow {α : Type} (times plus minus cub : α → α → α) (K Z : Fin 4 → Fin 4 → α)
    (d : Fin 4 → α) (w : α) (f : Frame) (h : Fin 4) : Row α :=
  ⟨column times minus cub K Z d f h f.k, column times minus cub K Z d f h f.l,
    rhs times plus minus Z d w f h⟩

theorem makeRow_models {K Z : FaceMatrix} {d : V} {w : ℝ} {B C : BoxMatrix} {D : Boxes} {W : I}
    (hk : ∀ a b, Mem (B a b) (K a b)) (hz : ∀ h b, Mem (C h b) (Z h b))
    (hd : ∀ b, Mem (D b) (d b)) (hw : Mem W w) (f : Frame) (h : Fin 4) :
    Models (makeRow mul add sub cubicBox B C D W f h)
      (makeRow (·*·) (·+·) (·-·) dividedCoeff K Z d w f h) := by
  have col (b : Fin 4) : Mem (column mul sub cubicBox B C D f h b)
      (column (·*·) (·-·) dividedCoeff K Z d f h b) := by
    have hb := mem_mul (hz h b) (hd b)
    by_cases he : h = b
    · simpa only [column, if_pos he] using
        mem_sub hb (mem_mul (hd h) (cubicBox_mem (hk h f.i) (hk h f.j)))
    · simpa only [column, if_neg he] using hb
  refine ⟨col f.k, col f.l, ?_⟩
  have hb := mem_sub (mem_mul (hz h f.i) (hd f.i)) (mem_mul (hz h f.j) (hd f.j))
  by_cases hi : h = f.i
  · simpa only [makeRow, rhs, if_pos hi] using mem_add hb (mem_mul (hd f.i) hw)
  by_cases hj : h = f.j
  · simpa only [makeRow, rhs, if_neg hi, if_pos hj] using mem_sub hb (mem_mul (hd f.j) hw)
  · simpa only [makeRow, rhs, if_neg hi, if_neg hj] using hb

def startCoord (inc diff : I) : Option I :=
  if 0 < inc.lo then checked (inter unitBox (divSigned diff inc)) else some unitBox

theorem startCoord_some {inc diff : I} {n den : ℝ} (hn : Mem diff n) (hd : Mem inc den)
    (ht : -1 ≤ n/den ∧ n/den ≤ 1) :
    ∃ v, startCoord inc diff = some v ∧ Mem v (n/den) := by
  have hb := unitBox_mem ht
  by_cases h : 0 < inc.lo
  · have hi := mem_inter hb (mem_divSigned hn hd (Or.inl h))
    exact ⟨_, by simpa only [startCoord, if_pos h] using checked_some hi, hi⟩
  · exact ⟨_, by simp [startCoord, h], hb⟩

def boundEdge (K Z : BoxMatrix) (d : Boxes) (q : I) (f : Frame) : Option Bounds := do
  let inc := sub q (scalar 1)
  let x ← startCoord inc (sub (K f.i f.k) (K f.j f.k))
  let y ← startCoord inc (sub (K f.i f.l) (K f.j f.l))
  let r := tab4 (makeRow mul add sub cubicBox K Z d (wBox q) f)
  fourRows r (x,y)

def direction (d : Boxes) (f : Frame) (p : Bounds) (a : Fin 4) : I :=
  if a = f.i then neg (d f.i) else if a = f.j then d f.j
  else if a = f.k then mul (d f.k) p.1 else mul (d f.l) p.2

def normBox (v : Boxes) : I :=
  let z := fun e : Fin 6 => sq (sub (v (left e)) (v (right e)))
  add (add (add (add (add (z 0) (z 1)) (z 2)) (z 3)) (z 4)) (z 5)

theorem normBox_mem {v : Boxes} {x : V} (hv : ∀ a, Mem (v a) (x a)) :
    Mem (normBox v) (∑ e, (x (left e) - x (right e))^2) := by
  have hh (e : Fin 6) := mem_sq (mem_sub (hv (left e)) (hv (right e)))
  rw [Fin.sum_univ_six]
  exact mem_add (mem_add (mem_add (mem_add (mem_add (hh 0) (hh 1)) (hh 2)) (hh 3)) (hh 4)) (hh 5)

def edgeExcludes (K Z : BoxMatrix) (d : Boxes) (q : I) (f : Frame) : Bool :=
  match boundEdge K Z d q f with
  | none => true
  | some p => disjoint (normBox (tab4 (direction d f p))) (add q (scalar 2))

def excludes_divided (P : BoxMatrix) (q : Fin 6 → I) (s : Boxes) : Bool :=
  let K := tab4 (fun a => tab4 (kBox q a))
  let Z := tab4 (fun h => tab4 (zBox P h))
  let d := tab4 (fun b => sqrt (s b))
  [0,1,2,3,4,5].any (fun e : Fin 6 => edgeExcludes K Z d (q e) (frame e))

theorem physical_rows {K : FaceMatrix} {d : V} (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (hg : GramEq K d) (e : Fin 6) (hq : K (left e) (right e) ≠ 1) (a : Fin 4) :
    let f := frame e
    let q := K f.i f.j
    let t' := t K f.i f.j
    Solves (makeRow (·*·) (·+·) (·-·) dividedCoeff K (Z (scaled K d)) d
      ((q-1)*(q+2)/2) f a) (t' f.k) (t' f.l) := by
  dsimp only
  let f := frame e
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := frame_distinct e
  obtain ⟨hi,hj⟩ := divided_ends hs hd f.i f.j hq
  have h := divided_rows hs hd hg f.i f.j hq a
  rw [frame_sum e, hi, hj] at h
  rcases frame_covers e a with ha | ha | ha | ha <;> subst a <;>
    simp only [f, Solves, makeRow, column, rhs, if_true, if_false, hij, hik, hil, hjk, hjl, hkl,
      Ne.symm hij, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl, Ne.symm hkl] at h ⊢ <;>
    linear_combination h

theorem edgeExcludes_sound {K : FaceMatrix} {d : V} (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (hg : GramEq K d) (ht : ∀ i j k, i ≠ j → j ≠ k →
      K i k - 1 ≤ (K i j - 1) + (K j k - 1)) (e : Fin 6) (hq : 1 < K (left e) (right e))
    {B C : BoxMatrix} {D : Boxes} {Q : I} (hk : ∀ a b, Mem (B a b) (K a b))
    (hz : ∀ h b, Mem (C h b) (Z (scaled K d) h b)) (hm : ∀ b, Mem (D b) (d b))
    (hQ : Mem Q (K (left e) (right e))) : edgeExcludes B C D Q (frame e) = false := by
  let f := frame e
  let t' := t K f.i f.j
  have qmem : Mem Q (K f.i f.j) := hQ
  have hij := (frame_distinct e).1
  have hb (a : Fin 4) := divided_bounds hs hd ht f.i f.j hij hq a
  have h₁ : Mem (scalar 1) (1 : ℝ) := by simpa using mem_scalar 1
  obtain ⟨bx, hx, mx⟩ := startCoord_some (mem_sub (hk f.i f.k) (hk f.j f.k))
    (mem_sub hQ h₁) (hb f.k)
  obtain ⟨by', hy, my⟩ := startCoord_some (mem_sub (hk f.i f.l) (hk f.j f.l))
    (mem_sub hQ h₁) (hb f.l)
  let r := tab4 (makeRow mul add sub cubicBox B C D (wBox Q) f)
  have hr (h : Fin 4) : Models (r h) (makeRow (·*·) (·+·) (·-·) dividedCoeff K (Z (scaled K d))
      d ((K f.i f.j - 1)*(K f.i f.j + 2)/2) f h) := by
    simpa only [r, tab4_apply] using makeRow_models hk hz hm (wBox_mem qmem) f h
  obtain ⟨p, hp, px, py⟩ := fourRows_some hr (physical_rows hs hd hg e hq.ne')
    (show Inside (bx,by') (t' f.k) (t' f.l) from ⟨mx,my⟩)
  have bounds : boundEdge B C D Q f = some p := by simpa [boundEdge, hx, hy, r] using hp
  obtain ⟨hi,hj⟩ := divided_ends hs hd f.i f.j hq.ne'
  obtain ⟨hij',hik,hil,hjk,hjl,hkl⟩ := frame_distinct e
  have hv (a : Fin 4) : Mem (tab4 (direction D f p) a) (d a * t' a) := by
    rw [tab4_apply]
    rcases frame_covers e a with ha | ha | ha | ha
    · subst a
      simpa only [t', f, direction, if_true, hi, mul_neg_one] using mem_neg (hm f.i)
    · subst a
      simpa only [t', f, direction, Ne.symm hij', if_false, if_true, hj, mul_one] using hm f.j
    · subst a
      simpa only [t', f, direction, Ne.symm hik, Ne.symm hjk, if_false, if_true] using
        mem_mul (hm f.k) px
    · subst a
      simpa only [t', f, direction, Ne.symm hil, Ne.symm hjl, Ne.symm hkl, if_false] using
        mem_mul (hm f.l) py
  have hn := normBox_mem hv
  rw [show (∑ e', (d (left e') * t' (left e') - d (right e') * t' (right e'))^2) =
      K f.i f.j + 2 from divided_norm hs hd hg f.i f.j hq.ne'] at hn
  have h₂ : Mem (scalar 2) (2 : ℝ) := by simpa using mem_scalar 2
  change edgeExcludes B C D Q f = false
  rw [edgeExcludes, bounds]
  exact not_disjoint hn (mem_add hQ h₂)

theorem excludes_divided_sound {K : FaceMatrix} {d : V} (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (hp : ∀ i, 0 ≤ d i) (hg : GramEq K d)
    (ho : ∀ i j, i ≠ j → 1 < K i j)
    (ht : ∀ i j k, i ≠ j → j ≠ k → K i k - 1 ≤ (K i j - 1) + (K j k - 1))
    {P : BoxMatrix} {q : Fin 6 → I} {s : Boxes}
    (hP : ∀ a b, Mem (P a b) (scaled K d a b))
    (hQ : ∀ e, Mem (q e) (K (left e) (right e))) (hS : ∀ b, Mem (s b) (d b ^ 2)) :
    excludes_divided P q s = false := by
  unfold excludes_divided
  apply List.any_eq_false.mpr
  intro e _
  have h := edgeExcludes_sound hs hd hg ht e (ho _ _ (frame_distinct e).1)
    (B := tab4 (fun a => tab4 (kBox q a))) (C := tab4 (fun a => tab4 (zBox P a)))
    (D := tab4 (fun b => sqrt (s b))) (Q := q e)
    (fun a b => by simpa only [tab4_apply] using kBox_mem hs hd hQ a b)
    (fun a b => by simpa only [tab4_apply] using zBox_mem hP a b)
    (fun b => by simpa only [tab4_apply] using mem_rootWitness (hS b) (hp b) (sqrt_ok (s b))) (hQ e)
  simp only [h, Bool.false_eq_true, not_false_eq_true]

end OMA.Morley.Divided
end

section
namespace OMA.Morley.Divided
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553

theorem physical_excludes_divided {K : FaceMatrix} {S d : Fin 4 → ℝ}
    (p : PhysicalData K S d) {P : BoxMatrix} {q : Fin 6 → I} {s : Boxes}
    (hP : ∀ i j, Mem (P i j) (scaled K d i j))
    (hQ : ∀ e, Mem (q e) (K (left e) (right e))) (hS : ∀ i, Mem (s i) (d i ^ 2)) :
    excludes_divided P q s = false :=
  excludes_divided_sound p.symm p.diag (fun i => (p.scales i).le) p.gram
    (fun i j h => (p.edges i j h).1)
    (fun i j k h₁ h₂ => (strict_triangle p.symm p.diag p.edges p.psd i j k h₁ h₂).le) hP hQ hS

end OMA.Morley.Divided
end
