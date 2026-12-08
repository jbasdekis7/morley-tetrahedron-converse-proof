import MorleyTetrahedron.Secant

/-! Outward-rounded interval arithmetic on integers at scale 2^-20. -/

section
namespace OMA.Morley.Dyadic

def U : ℤ := 1048576

structure I where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

def Raw (a : I) (z : ℝ) : Prop := (a.lo : ℝ) ≤ z ∧ z ≤ (a.hi : ℝ)
def Mem (a : I) (x : ℝ) : Prop := Raw a (x * (U : ℝ))

def point (n : ℤ) : I := ⟨n, n⟩
def scalar (n : ℤ) : I := point (n * U)
def inter (a b : I) : I := ⟨max a.lo b.lo, min a.hi b.hi⟩
def add (a b : I) : I := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : I) : I := ⟨-a.hi, -a.lo⟩
def sub (a b : I) : I := ⟨a.lo - b.hi, a.hi - b.lo⟩
def scale (k : ℤ) (a : I) : I := ⟨min (k*a.lo) (k*a.hi), max (k*a.lo) (k*a.hi)⟩
def ceilDiv (n d : ℤ) : ℤ := -((-n) / d)
def divInt (a : I) (d : ℤ) : I := ⟨a.lo / d, ceilDiv a.hi d⟩
def mul (a b : I) : I :=
  let w := a.lo*b.lo
  let x := a.lo*b.hi
  let y := a.hi*b.lo
  let z := a.hi*b.hi
  divInt ⟨min (min w x) (min y z), max (max w x) (max y z)⟩ U
def sq (a : I) : I :=
  let l := max 0 (max a.lo (-a.hi))
  let h := max (-a.lo) a.hi
  divInt ⟨l*l, h*h⟩ U
def ratioPositive (a b : I) : I :=
  ⟨(a.lo*U) / (if a.lo < 0 then b.lo else b.hi),
    ceilDiv (a.hi*U) (if a.hi < 0 then b.hi else b.lo)⟩
def divPositive (a b : I) : I := mul a (ratioPositive (scalar 1) b)
def divSigned (a b : I) : I :=
  if b.hi < 0 then ratioPositive (neg a) (neg b) else ratioPositive a b
def sqrtCeil (n : ℕ) : ℕ :=
  let r := n.sqrt
  if r*r < n then r + 1 else r
def sqrt (a : I) : I :=
  ⟨((a.lo*U).toNat.sqrt : ℕ), (sqrtCeil (a.hi*U).toNat : ℕ)⟩
def sqrtOK (a r : I) : Bool :=
  decide (0 ≤ r.lo ∧ 0 ≤ r.hi ∧ r.lo*r.lo ≤ max 0 (a.lo*U) ∧
    max 0 (a.hi*U) ≤ r.hi*r.hi)
def disjoint (a b : I) : Bool := decide (a.hi < b.lo ∨ b.hi < a.lo)

private theorem up : 0 < U := by decide
private theorem upR : (0 : ℝ) < U := Int.cast_pos.mpr up

theorem mem_point (n : ℤ) : Mem (point n) ((n : ℝ) / U) := by
  simp [Mem, Raw, point, ne_of_gt upR]

theorem mem_scalar (n : ℤ) : Mem (scalar n) (n : ℝ) := by
  simp [Mem, Raw, scalar, point]

theorem mem_inter {a b : I} {x : ℝ} (ha : Mem a x) (hb : Mem b x) : Mem (inter a b) x := by
  exact ⟨by simpa [inter] using max_le ha.1 hb.1, by simpa [inter] using le_min ha.2 hb.2⟩

theorem not_disjoint {a b : I} {x : ℝ} (ha : Mem a x) (hb : Mem b x) : disjoint a b = false := by
  have h₁ : (b.lo : ℝ) ≤ a.hi := hb.1.trans ha.2
  have h₂ : (a.lo : ℝ) ≤ b.hi := ha.1.trans hb.2
  simp [disjoint, not_lt_of_ge (Int.cast_le.mp h₁), not_lt_of_ge (Int.cast_le.mp h₂)]

theorem mem_add {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) : Mem (add a b) (x+y) := by
  simpa [Mem, Raw, add, add_mul] using And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem mem_neg {a : I} {x : ℝ} (ha : Mem a x) : Mem (neg a) (-x) := by
  simpa [Mem, Raw, neg] using And.intro (neg_le_neg ha.2) (neg_le_neg ha.1)

theorem mem_sub {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) : Mem (sub a b) (x-y) := by
  simpa [Mem, Raw, sub, sub_mul] using And.intro (sub_le_sub ha.1 hb.2) (sub_le_sub ha.2 hb.1)

private theorem fixed {l h x : ℝ} (hx : l ≤ x ∧ x ≤ h) (k : ℝ) :
    min (k*l) (k*h) ≤ k*x ∧ k*x ≤ max (k*l) (k*h) := by
  rcases le_total 0 k with hk | hk
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left hx.1 hk),
      (mul_le_mul_of_nonneg_left hx.2 hk).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left hx.2 hk),
      (mul_le_mul_of_nonpos_left hx.1 hk).trans (le_max_left ..)⟩

theorem mem_scale (k : ℤ) {a : I} {x : ℝ} (ha : Mem a x) : Mem (scale k a) ((k : ℝ)*x) := by
  simpa [Mem, Raw, scale, mul_assoc] using fixed ha (k : ℝ)

private theorem floor_bound (n d : ℤ) (hd : 0 < d) : ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / d := by
  apply (le_div_iff₀ (Int.cast_pos.mpr hd : (0 : ℝ) < d)).mpr
  exact_mod_cast Int.ediv_mul_le n (ne_of_gt hd)

private theorem ceil_bound (n d : ℤ) (hd : 0 < d) : (n : ℝ) / d ≤ (ceilDiv n d : ℝ) := by
  simpa [ceilDiv, neg_div] using neg_le_neg (floor_bound (-n) d hd)

private theorem raw_divInt {a : I} {z : ℝ} (ha : Raw a z) (d : ℤ) (hd : 0 < d) :
    Raw (divInt a d) (z / d) :=
  ⟨(floor_bound a.lo d hd).trans (div_le_div_of_nonneg_right ha.1 (Int.cast_nonneg hd.le)),
   (div_le_div_of_nonneg_right ha.2 (Int.cast_nonneg hd.le)).trans (ceil_bound a.hi d hd)⟩

theorem mem_divInt {a : I} {x : ℝ} (ha : Mem a x) (d : ℤ) (hd : 0 < d) :
    Mem (divInt a d) (x / d) := by
  simpa only [Mem, div_mul_eq_mul_div] using raw_divInt ha d hd

private theorem corners {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have ha := fixed hy a
  have hb := fixed hy b
  have h := fixed hx y
  rw [mul_comm y x, mul_comm y a, mul_comm y b] at h
  exact ⟨(min_le_min ha.1 hb.1).trans h.1, h.2.trans (max_le_max ha.2 hb.2)⟩

private theorem cancelUnit (x y : ℝ) :
    (x*(U : ℝ)*(y*U)) / U = x*y*U := by
  rw [show x*(U : ℝ)*(y*U) = x*y*U*U by ring, mul_div_cancel_right₀ _ (ne_of_gt upR)]

theorem mem_mul {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) : Mem (mul a b) (x*y) := by
  unfold mul Mem
  rw [← cancelUnit]
  apply raw_divInt _ U up
  simpa only [Raw, Int.cast_min, Int.cast_max, Int.cast_mul] using corners ha hb

theorem mem_sq {a : I} {x : ℝ} (ha : Mem a x) : Mem (sq a) (x^2) := by
  let v := x*(U : ℝ)
  have hl : max (0 : ℝ) (max (a.lo : ℝ) (-a.hi)) ≤ |v| :=
    max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _)) ((neg_le_neg ha.2).trans (neg_le_abs _)))
  have hu : |v| ≤ max (-(a.lo : ℝ)) a.hi := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left ..)).trans (by simpa using ha.1), ha.2.trans (le_max_right ..)⟩
  have hl' := mul_self_le_mul_self (le_max_left ..) hl
  have hu' := mul_self_le_mul_self (abs_nonneg _) hu
  unfold sq Mem
  rw [pow_two, ← cancelUnit]
  apply raw_divInt _ U up
  simpa only [Raw, Int.cast_mul, Int.cast_max, Int.cast_neg, Int.cast_zero, abs_mul_abs_self, v]
    using And.intro hl' hu'

private theorem negRatio {n s t : ℝ} (hn : n ≤ 0) (hs : 0 < s) (hst : s ≤ t) :
    n / s ≤ n / t :=
  (div_le_div_iff₀ hs (hs.trans_le hst)).mpr (mul_le_mul_of_nonpos_left hst hn)

private theorem loRatio (n : ℤ) {b : I} {v : ℝ} (hb : Raw b v) (hp : 0 < b.lo) :
    (((n*U) / (if n < 0 then b.lo else b.hi) : ℤ) : ℝ) ≤ (n : ℝ)*U/v := by
  have lp : (0 : ℝ) < b.lo := Int.cast_pos.mpr hp
  have vp := lp.trans_le hb.1
  have tp : 0 < b.hi := Int.cast_pos.mp (vp.trans_le hb.2)
  by_cases h : n < 0
  · rw [if_pos h]
    refine (floor_bound _ _ hp).trans ?_
    rw [Int.cast_mul]
    exact negRatio (mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr h.le) upR.le) lp hb.1
  · rw [if_neg h]
    refine (floor_bound _ _ tp).trans ?_
    rw [Int.cast_mul]
    exact div_le_div_of_nonneg_left (mul_nonneg (Int.cast_nonneg (le_of_not_gt h)) upR.le) vp hb.2

private theorem hiRatio (n : ℤ) {b : I} {v : ℝ} (hb : Raw b v) (hp : 0 < b.lo) :
    (n : ℝ)*U/v ≤ (ceilDiv (n*U) (if n < 0 then b.hi else b.lo) : ℝ) := by
  have lp : (0 : ℝ) < b.lo := Int.cast_pos.mpr hp
  have vp := lp.trans_le hb.1
  have tp : 0 < b.hi := Int.cast_pos.mp (vp.trans_le hb.2)
  by_cases h : n < 0
  · rw [if_pos h]
    refine le_trans ?_ (ceil_bound _ _ tp)
    rw [Int.cast_mul]
    exact negRatio (mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr h.le) upR.le) vp hb.2
  · rw [if_neg h]
    refine le_trans ?_ (ceil_bound _ _ hp)
    rw [Int.cast_mul]
    exact div_le_div_of_nonneg_left (mul_nonneg (Int.cast_nonneg (le_of_not_gt h)) upR.le) lp hb.1

theorem mem_ratioPositive {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) (hp : 0 < b.lo) :
    Mem (ratioPositive a b) (x/y) := by
  have vp := (Int.cast_pos.mpr hp : (0 : ℝ) < b.lo).trans_le hb.1
  have e : x*(U : ℝ)*U / (y*U) = x/y*U := by
    rw [mul_div_mul_right _ _ (ne_of_gt upR), div_mul_eq_mul_div]
  unfold Mem Raw ratioPositive
  rw [← e]
  exact ⟨(loRatio _ hb hp).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha.1 upR.le) vp.le),
         (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha.2 upR.le) vp.le).trans (hiRatio _ hb hp)⟩

theorem mem_divPositive {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) (hp : 0 < b.lo) :
    Mem (divPositive a b) (x/y) := by
  simpa [divPositive, div_eq_mul_inv] using mem_mul ha (mem_ratioPositive (mem_scalar 1) hb hp)

theorem mem_divSigned {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y)
    (hp : 0 < b.lo ∨ b.hi < 0) : Mem (divSigned a b) (x/y) := by
  unfold divSigned
  split
  · rename_i h
    simpa using mem_ratioPositive (mem_neg ha) (mem_neg hb) (by simpa [neg] using h)
  · rename_i h
    exact mem_ratioPositive ha hb (hp.resolve_right h)

private theorem sqrtCeil_bound (n : ℕ) : n ≤ sqrtCeil n * sqrtCeil n := by
  by_cases h : n.sqrt*n.sqrt < n
  · simpa [sqrtCeil, h] using (Nat.lt_succ_sqrt n).le
  · simpa only [sqrtCeil, if_neg h] using le_of_not_gt h

theorem sqrt_ok (a : I) : sqrtOK a (sqrt a) = true := by
  let l := (a.lo*U).toNat
  let h := (a.hi*U).toNat
  have hl : (l.sqrt : ℤ) * l.sqrt ≤ (l : ℤ) := by exact_mod_cast Nat.sqrt_le l
  have hh : (h : ℤ) ≤ (sqrtCeil h : ℤ) * sqrtCeil h := by exact_mod_cast sqrtCeil_bound h
  apply decide_eq_true
  refine ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, ?_, ?_⟩
  · simpa only [sqrt, l, Int.toNat_eq_max, max_comm] using hl
  · simpa only [sqrt, h, Int.toNat_eq_max, max_comm] using hh

theorem mem_rootWitness {a r : I} {x : ℝ} (ha : Mem a (x^2)) (hx : 0 ≤ x)
    (hc : sqrtOK a r = true) : Mem r x := by
  obtain ⟨rl, rh, lo, hi⟩ := of_decide_eq_true hc
  have hl : (r.lo : ℝ)*r.lo ≤ max 0 ((a.lo : ℝ)*U) := by exact_mod_cast lo
  have hh : max 0 ((a.hi : ℝ)*U) ≤ (r.hi : ℝ)*r.hi := by exact_mod_cast hi
  have hp := mul_nonneg hx upR.le
  have e : (x^2*(U : ℝ))*U = (x*U)*(x*U) := by ring
  have al := mul_le_mul_of_nonneg_right ha.1 upR.le
  have ah := mul_le_mul_of_nonneg_right ha.2 upR.le
  rw [e] at al ah
  exact ⟨(mul_self_le_mul_self_iff (Int.cast_nonneg rl) hp).mpr
      (hl.trans (max_le (mul_self_nonneg _) al)),
    (mul_self_le_mul_self_iff hp (Int.cast_nonneg rh)).mpr
      (ah.trans ((le_max_right ..).trans hh))⟩

theorem mem_sqrtWitness {a r : I} {x : ℝ} (ha : Mem a x) (hx : 0 ≤ x)
    (hc : sqrtOK a r = true) : Mem r (Real.sqrt x) :=
  mem_rootWitness (by simpa only [Real.sq_sqrt hx] using ha) (Real.sqrt_nonneg _) hc

theorem mem_sqrt {a : I} {x : ℝ} (ha : Mem a x) (hx : 0 ≤ x) : Mem (sqrt a) (Real.sqrt x) :=
  mem_sqrtWitness ha hx (sqrt_ok a)

end OMA.Morley.Dyadic
end

section
namespace OMA.Morley.Dyadic

def midpoint (a : I) : ℤ := (a.lo + a.hi) / 2
def left (a : I) (m : ℤ) : I := ⟨a.lo, m⟩
def right (a : I) (m : ℤ) : I := ⟨m, a.hi⟩

theorem mem_split {a : I} {x : ℝ} (ha : Mem a x) (m : ℤ) :
    Mem (left a m) x ∨ Mem (right a m) x := by
  rcases le_total (x * (U : ℝ)) (m : ℝ) with h | h
  · exact Or.inl ⟨ha.1, h⟩
  · exact Or.inr ⟨h, ha.2⟩

def BoxMem {ι : Type} (b : ι → I) (x : ι → ℝ) : Prop := ∀ i, Mem (b i) (x i)

theorem box_split {ι : Type} [DecidableEq ι] {b : ι → I} {x : ι → ℝ}
    (hx : BoxMem b x) (i : ι) (m : ℤ) :
    BoxMem (Function.update b i (left (b i) m)) x ∨
    BoxMem (Function.update b i (right (b i) m)) x := by
  have h (v : I) (hv : Mem v (x i)) : BoxMem (Function.update b i v) x := by
    intro j
    by_cases he : j = i
    · subst j
      simpa only [Function.update_self] using hv
    · simpa only [Function.update_of_ne he] using hx j
  exact (mem_split (hx i) m).imp (h _) (h _)

inductive Branch (α : Type) where
  | closed
  | split (l r : α)
  | unresolved

end OMA.Morley.Dyadic
end
