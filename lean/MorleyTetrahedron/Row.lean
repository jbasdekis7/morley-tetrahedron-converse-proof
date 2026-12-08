import MorleyTetrahedron.ReflectionTest

/-! Dyadic enclosure of one row: the diagonal radical and its centred form. -/

section

namespace OMA.Morley.Row
open OMA.Morley.Dyadic

abbrev Box := Fin 3 → I
abbrev Triple := OMA.MorleySecant.Triple
abbrev BoxMem (a : Box) (x : Triple) := ∀ i, Mem (a i) (x i)
noncomputable abbrev total := OMA.MorleySecant.total
noncomputable abbrev variance := OMA.MorleySecant.variance
noncomputable abbrev disc := OMA.MorleySecant.disc
noncomputable abbrev value := OMA.MorleySecant.rowValue
noncomputable def height (x : Triple) := Real.sqrt (disc x)

def totalBox (a : Box) := add (add (a 0) (a 1)) (a 2)

def varianceBox (a : Box) :=
  add (add (sq (sub (a 0) (a 1))) (sq (sub (a 1) (a 2)))) (sq (sub (a 2) (a 0)))

def discBox (a : Box) :=
  sub (add (scalar 1) (scale 4 (totalBox a))) (scale 16 (varianceBox a))

def valueBox (t h : I) := divInt (sub (add (scalar 1) (scale 2 t)) h) 6

def centerOK (a : Box) : Bool := decide (U < (discBox a).lo)

def mid (b : I) : ℤ := (b.lo + b.hi).tdiv 2
def midBoxes (a : Box) : Box := fun i => point (mid (a i))
noncomputable def midValues (a : Box) : Triple := fun i => (mid (a i) : ℝ) / U
def offsets (a : Box) : Box := fun i => sub (a i) (midBoxes a i)

def allPoint (a : Box) : Bool :=
  (a 0).lo == (a 0).hi && (a 1).lo == (a 1).hi && (a 2).lo == (a 2).hi

def rowBasic (a : Box) : Option (I × I) :=
  let d := discBox a
  if d.hi ≤ U then none else
    let h := Dyadic.sqrt ⟨max U d.lo, d.hi⟩
    some (valueBox (totalBox a) h, h)

def taylorBox (c u : Box) (h : I) : I :=
  let t := totalBox c
  let h₀ := Dyadic.sqrt (discBox c)
  let s₀ := valueBox t h₀
  let z := fun i => sub (sub (scale 4 (c i)) t) s₀
  let lin := add s₀ (totalBox fun i => mul (divPositive (scale 2 (z i)) h₀) (u i))
  let v := scale 16 (varianceBox u)
  let grad := fun i => sub (scalar 4) (scale 32 (sub (scale 3 (c i)) t))
  let delta := sub (totalBox fun i => mul (grad i) (u i)) v
  let r := divPositive (sq delta) (sq (add h₀ h))
  let rem := divInt (divPositive (add v r) h₀) 12
  add lin rem

def pack (s h : I) : Option (I × I) :=
  if s.lo ≤ s.hi then some (s, h) else none

def rowRange (a : Box) : Option (I × I) :=
  (rowBasic a).bind fun p =>
    if allPoint a = true ∨ centerOK (midBoxes a) = false then some p else
      pack (inter p.1 (taylorBox (midBoxes a) (offsets a) p.2)) p.2

def broadBounds : I := ⟨U / 16, U⟩

def clipDiagonal (a : Box) (s bounds : I) : I :=
  let t := inter s bounds
  ⟨t.lo, min t.hi (min (a 0).hi (min (a 1).hi (a 2).hi))⟩

def diagonal (a : Box) (bounds : I := broadBounds) : Option (I × I) :=
  (rowRange a).bind fun p => pack (clipDiagonal a p.1 bounds) p.2

private theorem unit_pos : 0 < U := by decide
private theorem unit_pos_real : (0 : ℝ) < U := Int.cast_pos.mpr unit_pos

theorem mem_total {a : Box} {x : Triple} (hx : BoxMem a x) : Mem (totalBox a) (total x) := by
  rw [total, OMA.MorleySecant.total, Fin.sum_univ_three]
  exact mem_add (mem_add (hx 0) (hx 1)) (hx 2)

theorem mem_variance {a : Box} {x : Triple} (hx : BoxMem a x) :
    Mem (varianceBox a) (variance x) :=
  mem_add (mem_add (mem_sq (mem_sub (hx 0) (hx 1))) (mem_sq (mem_sub (hx 1) (hx 2))))
    (mem_sq (mem_sub (hx 2) (hx 0)))

theorem mem_disc {a : Box} {x : Triple} (hx : BoxMem a x) : Mem (discBox a) (disc x) := by
  change Mem _ (1 + 4*total x - 16*variance x)
  simpa only [discBox, Int.cast_one, Int.cast_ofNat] using
    mem_sub (mem_add (mem_scalar 1) (mem_scale 4 (mem_total hx))) (mem_scale 16 (mem_variance hx))

private theorem mem_valueBox {t h : I} {b r : ℝ} (ht : Mem t b) (hh : Mem h r) :
    Mem (valueBox t h) ((1 + 2*b-r)/6) := by
  simpa only [valueBox, Int.cast_one, Int.cast_ofNat] using
    mem_divInt (mem_sub (mem_add (mem_scalar 1) (mem_scale 2 ht)) hh) 6 (by decide)

theorem mid_mem (a : Box) : BoxMem (midBoxes a) (midValues a) :=
  fun i => mem_point (mid (a i))

theorem centerOK_sound {a : Box} {x : Triple} (hx : BoxMem a x) (hc : centerOK a = true) :
    1 < disc x := by
  have hd : U < (discBox a).lo := of_decide_eq_true hc
  apply (mul_lt_mul_iff_left₀ unit_pos_real).mp
  rw [one_mul]
  exact (Int.cast_lt.mpr hd).trans_le (mem_disc hx).1

theorem height_gt_one_iff {x : Triple} : 1 < height x ↔ 1 < disc x := by
  simpa only [not_le, height] using not_congr (Real.sqrt_le_one (x := disc x))

private theorem sqrt_unit_lower {d : I} (hd : U ≤ d.lo) : U ≤ (Dyadic.sqrt d).lo := by
  have m : (1048576 : ℕ)*1048576 ≤ (d.lo*U).toNat :=
    Int.toNat_le_toNat (mul_le_mul_of_nonneg_right hd unit_pos.le)
  exact Int.ofNat_le.mpr (Nat.le_sqrt.mpr m)

private theorem sq_unit_lower {d : I} (hd : U ≤ d.lo) : U ≤ (sq d).lo := by
  let k := max 0 (max d.lo (-d.hi))
  have hk : U ≤ k := hd.trans ((le_max_left ..).trans (le_max_right ..))
  change U ≤ k*k/U
  exact (Int.le_ediv_iff_mul_le unit_pos).mpr (mul_le_mul hk hk unit_pos.le (unit_pos.le.trans hk))

theorem rowBasic_root_lower {a : Box} {p : I × I} (he : rowBasic a = some p) :
    U ≤ p.2.lo := by
  by_cases hc : (discBox a).hi ≤ U
  · simp [rowBasic, hc] at he
  · simp only [rowBasic, if_neg hc, Option.some.injEq] at he
    subst p
    exact sqrt_unit_lower (le_max_left ..)

theorem rowBasic_sound {a : Box} {x : Triple} (hx : BoxMem a x) (hd : 1 < disc x) :
    ∃ p, rowBasic a = some p ∧ Mem p.1 (value x) ∧ Mem p.2 (height x) := by
  let d := discBox a
  have hm := mem_disc hx
  have hs : (U : ℝ) < disc x * U := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hd unit_pos_real
  have hi : U < d.hi := Int.cast_lt.mp (hs.trans_le hm.2)
  have hc : Mem (⟨max U d.lo, d.hi⟩ : I) (disc x) :=
    ⟨by simpa only [Int.cast_max] using max_le hs.le hm.1, hm.2⟩
  let h := Dyadic.sqrt ⟨max U d.lo, d.hi⟩
  have hr : Mem h (height x) := mem_sqrt hc (zero_lt_one.trans hd).le
  refine ⟨(valueBox (totalBox a) h, h), ?_, mem_valueBox (mem_total hx) hr, hr⟩
  simp only [rowBasic, h, d, if_neg (not_le.mpr hi)]

theorem taylor_sound {c u : Box} {x y : Triple} {r : I} (hc : BoxMem c y)
    (hu : BoxMem u fun i => x i - y i) (hcenter : centerOK c = true)
    (hd : 1 < disc x) (hr : Mem r (height x)) (hl : U ≤ r.lo) :
    Mem (taylorBox c u r) (value x) := by
  let r₀ := Dyadic.sqrt (discBox c)
  let s₀ := valueBox (totalBox c) r₀
  let z := fun i => sub (sub (scale 4 (c i)) (totalBox c)) s₀
  let g := fun i => sub (scalar 4) (scale 32 (sub (scale 3 (c i)) (totalBox c)))
  have hy := centerOK_sound hc hcenter
  have hy₀ : 0 ≤ disc y := (zero_lt_one.trans hy).le
  have hx₀ : 0 ≤ disc x := (zero_lt_one.trans hd).le
  have hl₀ : U ≤ r₀.lo := sqrt_unit_lower (le_of_lt (of_decide_eq_true hcenter))
  have hpos := unit_pos.trans_le hl₀
  have hsum : U ≤ (add r₀ r).lo :=
    hl₀.trans (le_add_of_nonneg_right (unit_pos.le.trans hl))
  have hr₀ : Mem r₀ (height y) := mem_sqrt (mem_disc hc) hy₀
  have hs₀ : Mem s₀ (value y) := mem_valueBox (mem_total hc) hr₀
  have hz (i : Fin 3) : Mem (z i) (4*y i - total y - value y) :=
    mem_sub (mem_sub (mem_scale 4 (hc i)) (mem_total hc)) hs₀
  have hg (i : Fin 3) : Mem (g i) (4 - 32*(3*y i - total y)) :=
    mem_sub (mem_scalar 4) (mem_scale 32 (mem_sub (mem_scale 3 (hc i)) (mem_total hc)))
  have hlin := mem_add hs₀ (mem_total (fun i =>
    mem_mul (mem_divPositive (mem_scale 2 (hz i)) hr₀ hpos) (hu i)))
  have hv := mem_scale 16 (mem_variance hu)
  have hdelta := mem_sub (mem_total (fun i => mem_mul (hg i) (hu i))) hv
  have hdif : Mem (sub (totalBox fun i => mul (g i) (u i)) (scale 16 (varianceBox u)))
      (disc x - disc y) := by
    rw [OMA.MorleySecant.disc_delta]
    exact hdelta
  have hquot := mem_divPositive (mem_sq hdif) (mem_sq (mem_add hr₀ hr))
    (unit_pos.trans_le (sq_unit_lower hsum))
  have hrem := mem_divInt (mem_divPositive (mem_add hv hquot) hr₀ hpos) 12 (by decide)
  have hfinal := mem_add hlin hrem
  have hcy : 0 < height y := (Real.sqrt_pos.mpr (zero_lt_one.trans hy))
  have hcx : 0 < height x := (Real.sqrt_pos.mpr (zero_lt_one.trans hd))
  have he := OMA.MorleySecant.row_remainder x y (height x) (height y)
    (Real.sq_sqrt hx₀) (Real.sq_sqrt hy₀) hcy.ne' (add_pos hcy hcx).ne'
  have identity : value x = value y +
      (total fun i => 2*(4*y i-total y-value y)/height y*(x i-y i)) +
      (16*variance (fun i => x i-y i) + (disc x-disc y)^2/(height y+height x)^2)/(12*height y) := he
  rw [identity]
  change Mem (taylorBox c u r) _ at hfinal
  simpa only [Int.cast_ofNat, div_div, mul_comm (height y) 12] using hfinal

private theorem pack_mem {s : I} (h : I) {v : ℝ} (hs : Mem s v) :
    pack s h = some (s, h) := by
  have hl : s.lo ≤ s.hi := Int.cast_le.mp (hs.1.trans hs.2)
  simp only [pack, if_pos hl]

theorem rowRange_sound {a : Box} {x : Triple} (hx : BoxMem a x) (hd : 1 < disc x) :
    ∃ p, rowRange a = some p ∧ Mem p.1 (value x) ∧ Mem p.2 (height x) := by
  obtain ⟨p, hp, hs, hr⟩ := rowBasic_sound hx hd
  unfold rowRange
  rw [hp, Option.bind_some]
  split
  · exact ⟨p, rfl, hs, hr⟩
  · rename_i hn
    have hcenter : centerOK (midBoxes a) = true :=
      Bool.eq_true_of_not_eq_false (fun hf => hn (Or.inr hf))
    have ht := taylor_sound (mid_mem a) (fun i => mem_sub (hx i) (mid_mem a i))
      hcenter hd hr (rowBasic_root_lower hp)
    have hi := mem_inter hs ht
    exact ⟨_, pack_mem _ hi, hi, hr⟩

private theorem pack_root {s h : I} {p : I × I} (hp : pack s h = some p) : p.2 = h := by
  unfold pack at hp
  split at hp
  · cases hp; rfl
  · contradiction

theorem rowRange_root_lower {a : Box} {p : I × I} (hp : rowRange a = some p) :
    U ≤ p.2.lo := by
  unfold rowRange at hp
  cases hb : rowBasic a with
  | none => simp [hb] at hp
  | some q =>
    rw [hb, Option.bind_some] at hp
    split at hp
    · cases hp; exact rowBasic_root_lower hb
    · rw [pack_root hp]
      exact rowBasic_root_lower hb

theorem mem_clipDiagonal {a : Box} {s bounds : I} {x : Triple} {v : ℝ}
    (hx : BoxMem a x) (hs : Mem s v) (hb : Mem bounds v) (hm : ∀ i, v ≤ x i) :
    Mem (clipDiagonal a s bounds) v := by
  have ht := mem_inter hs hb
  have hu (i : Fin 3) : v * (U : ℝ) ≤ (a i).hi :=
    (mul_le_mul_of_nonneg_right (hm i) unit_pos_real.le).trans (hx i).2
  refine ⟨ht.1, ?_⟩
  simpa only [clipDiagonal, Int.cast_min] using
    (le_min ht.2 (le_min (hu 0) (le_min (hu 1) (hu 2))))

theorem diagonal_sound {a : Box} {x : Triple} {bounds : I} (hx : BoxMem a x)
    (hd : 1 < disc x) (hb : Mem bounds (value x)) (hm : ∀ i, value x ≤ x i) :
    ∃ p, diagonal a bounds = some p ∧ Mem p.1 (value x) ∧ Mem p.2 (height x) := by
  obtain ⟨p, hp, hs, hr⟩ := rowRange_sound hx hd
  have ht := mem_clipDiagonal hx hs hb hm
  refine ⟨(clipDiagonal a p.1 bounds, p.2), ?_, ht, hr⟩
  simpa only [diagonal, hp, Option.bind_some] using pack_mem p.2 ht

theorem diagonal_root_lower {a : Box} {bounds : I} {p : I × I} (hp : diagonal a bounds = some p) :
    U ≤ p.2.lo := by
  unfold diagonal at hp
  cases hr : rowRange a with
  | none => simp [hr] at hp
  | some q =>
    rw [hr, Option.bind_some] at hp
    rw [pack_root hp]
    exact rowRange_root_lower hr

noncomputable def gramDiag (x : Triple) (s : ℝ) :=
  4 * (s^2 + ∑ i, (x i)^2) - (s + total x)^2

theorem square_identity (x : Triple) (s : ℝ) :
    (1 + 2*total x - 6*s)^2 - disc x = 12 * (gramDiag x s - s) := by
  simp only [gramDiag, OMA.MorleySecant.disc, OMA.MorleySecant.total,
    OMA.MorleySecant.variance, Fin.sum_univ_three]
  ring

theorem smaller_branch {x : Triple} {s : ℝ} (hg : gramDiag x s = s) (hm : ∀ i, s < x i) :
    1 < disc x ∧ height x = 1 + 2*total x - 6*s ∧ value x = s := by
  have hpos : 1 < 1 + 2*total x - 6*s := by
    rw [total, OMA.MorleySecant.total, Fin.sum_univ_three]
    linarith only [hm 0, hm 1, hm 2]
  have hn := (zero_lt_one.trans hpos).le
  have hsq := square_identity x s
  rw [hg, sub_self, mul_zero, sub_eq_zero] at hsq
  have hh : height x = 1 + 2*total x - 6*s := by
    rw [height, ← hsq, Real.sqrt_sq hn]
  refine ⟨height_gt_one_iff.mp (hh.symm ▸ hpos), hh, ?_⟩
  change (1 + 2*total x - height x)/6 = s
  rw [hh]
  ring

theorem center_feasible {a : Box} {x : Triple} (hx : BoxMem a x) (hc : centerOK a = true) :
    1 < height x ∧ gramDiag x (value x) = value x ∧
      ∃ p, rowBasic a = some p ∧ Mem p.1 (value x) ∧ Mem p.2 (height x) := by
  have hd := centerOK_sound hx hc
  refine ⟨height_gt_one_iff.mpr hd, ?_, rowBasic_sound hx hd⟩
  have he := square_identity x (value x)
  have hh : 1 + 2*total x - 6*value x = height x := by
    unfold value OMA.MorleySecant.rowValue height
    ring
  rw [hh, height, Real.sq_sqrt (zero_lt_one.trans hd).le, sub_self] at he
  linarith only [he]

theorem matrix_gramDiag (P : OMA.S_arxiv_2609_06553.FaceMatrix) (i : Fin 4) :
    OMA.MorleySecant.N P i i = gramDiag (OMA.MorleySecant.others P i) (P i i) := by
  have h := OMA.MorleySecant.row_discriminant P i
  rw [OMA.MorleySecant.h, OMA.MorleySecant.off_total] at h
  linarith only [h, square_identity (OMA.MorleySecant.others P i) (P i i)]

theorem physical_diagonal {a : Box} {bounds : I} {P : OMA.S_arxiv_2609_06553.FaceMatrix}
    (i : Fin 4) (hx : BoxMem a (OMA.MorleySecant.others P i))
    (hg : OMA.MorleySecant.N P i i = P i i) (hm : ∀ j, i ≠ j → P i i < P i j)
    (hb : Mem bounds (P i i)) :
    ∃ p, diagonal a bounds = some p ∧ Mem p.1 (P i i) ∧ Mem p.2 (OMA.MorleySecant.h P i) := by
  have hm' (k : Fin 3) : P i i < OMA.MorleySecant.others P i k :=
    hm _ (Fin.succAbove_ne i k).symm
  have ⟨hd, hh, hs⟩ := smaller_branch ((matrix_gramDiag P i).symm.trans hg) hm'
  have hh' : height (OMA.MorleySecant.others P i) = OMA.MorleySecant.h P i := by
    simpa only [OMA.MorleySecant.h, OMA.MorleySecant.off_total] using hh
  obtain ⟨p, hp, hv, hr⟩ := diagonal_sound hx hd (hs.symm ▸ hb) (fun k => hs.symm ▸ (hm' k).le)
  exact ⟨p, hp, hs ▸ hv, hh' ▸ hr⟩

end OMA.Morley.Row
end
