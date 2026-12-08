import MorleyTetrahedron.Physical

/-! Scaled Gram coordinates, diagonal radicals and exact secant identities.
The Gram normalisation also appears in @Air-crypto's reduction R1 (PR #140275). The triangle
input to the short-edge bounds follows @kenja-b's note #454383. -/

section

namespace OMA.MorleySecant
open Matrix OMA.S_arxiv_2609_06553

abbrev V := Fin 4 → ℝ

def GramEq (K : FaceMatrix) (d : V) : Prop :=
  normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K

noncomputable def W : FaceMatrix :=
  (4 : ℝ) • (1 : FaceMatrix) - vecMulVec (fun _ => 1) (fun _ => 1)

noncomputable def scaled (K : FaceMatrix) (d : V) := diagonal d * K * diagonal d

noncomputable def G (u v : V) : ℝ :=
  4 * (∑ b, u b * v b) - (∑ b, u b) * ∑ b, v b

noncomputable def N (P : FaceMatrix) : FaceMatrix := Matrix.of fun i j => G (P i) (P j)

noncomputable def Z (P : FaceMatrix) (i b : Fin 4) := 4 * P i b - ∑ a, P i a

noncomputable def T (P : FaceMatrix) (i : Fin 4) := (∑ b, P i b) - P i i

noncomputable def h (P : FaceMatrix) (i : Fin 4) := 1 + 2 * T P i - 6 * P i i

noncomputable def prod (P : FaceMatrix) (i j : Fin 4) := P i i * P j j

noncomputable def coeff (P : FaceMatrix) (i j : Fin 4) := 2 * N P i j - 3 * P i j

noncomputable def F (P : FaceMatrix) (i j : Fin 4) := P i j ^ 3 + prod P i j * coeff P i j

def Diag (P : FaceMatrix) : Prop := ∀ i, N P i i = P i i

noncomputable def phi (q : ℝ) := (3*q - q^3)/2

theorem scaled_apply (K : FaceMatrix) (d : V) (i j : Fin 4) :
    scaled K d i j = d i * K i j * d j := by simp only [scaled, mul_diagonal, diagonal_mul]

theorem scaled_symm {K : FaceMatrix} (hs : Kᵀ = K) (d : V) : (scaled K d)ᵀ = scaled K d := by
  ext i j
  have s : K j i = K i j := congrFun (congrFun hs i) j
  simp only [transpose_apply, scaled_apply, s]
  ring

theorem scaled_diag {K : FaceMatrix} (hd : ∀ i, K i i = 1) (d : V) (i : Fin 4) :
    scaled K d i i = d i ^ 2 := by rw [scaled_apply, hd]; ring

theorem gram_matrix (P : FaceMatrix) : N P = P * W * Pᵀ := by
  ext i j
  simp only [N, of_apply, G, W, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_vecMulVec,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, transpose_apply, mul_one, Fin.sum_univ_four]
  ring

theorem weighted_W (d : V) : scaled W d =
    (4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d := by
  ext i j
  simp only [scaled_apply, W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, vecMulVec_apply, diagonal_apply, one_mul]
  by_cases hij : i = j
  · subst j; simp; ring
  · simp [hij]

theorem row_normal {K : FaceMatrix} {d : V} (hs : Kᵀ = K) (he : GramEq K d) :
    N (K * diagonal d) = normalGram K := by
  rw [gram_matrix, transpose_mul, diagonal_transpose, hs]
  calc
    _ = K * scaled W d * K := by simp only [scaled, Matrix.mul_assoc]
    _ = _ := by rw [weighted_W]; exact he.symm

theorem scaled_normal {K : FaceMatrix} {d : V} (hs : Kᵀ = K) (he : GramEq K d) :
    N (scaled K d) = scaled (normalGram K) d := by
  rw [gram_matrix, scaled_symm hs]
  calc
    _ = scaled (K * scaled W d * K) d := by simp only [scaled, Matrix.mul_assoc]
    _ = _ := by rw [weighted_W, ← he]

theorem physical_equations {K : FaceMatrix} {d : V} (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (he : GramEq K d) :
    Diag (scaled K d) ∧ ∀ i j, F (scaled K d) i j = 0 := by
  have hn := scaled_normal hs he
  constructor
  · intro i
    rw [hn, scaled_apply, scaled_apply]
    norm_num [normalGram, hd]
  · intro i j
    simp only [F, prod, coeff, hn, scaled_apply, hd, normalGram, of_apply]
    ring

abbrev Triple := Fin 3 → ℝ

def others (P : FaceMatrix) (i : Fin 4) : Triple := fun b => P i (i.succAbove b)
noncomputable def total (x : Triple) := ∑ b, x b
noncomputable def variance (x : Triple) := (x 0-x 1)^2 + (x 1-x 2)^2 + (x 2-x 0)^2
noncomputable def disc (x : Triple) := 1 + 4 * total x - 16 * variance x
noncomputable def rowValue (x : Triple) := (1 + 2 * total x - Real.sqrt (disc x))/6

theorem off_total (P : FaceMatrix) (i : Fin 4) : T P i = total (others P i) := by
  unfold T total others
  rw [Fin.sum_univ_succAbove (P i) i]
  ring

theorem row_discriminant (P : FaceMatrix) (i : Fin 4) :
    (h P i)^2 - disc (others P i) = 12 * (N P i i - P i i) := by
  simp only [h, off_total, N, of_apply, G, disc, total, variance, others,
    Fin.sum_univ_succAbove (P i) i, Fin.sum_univ_succAbove (fun b => P i b * P i b) i,
    Fin.sum_univ_three]
  ring

theorem disc_delta (x c : Triple) :
    disc x - disc c =
      (∑ b, (4 - 32*(3*c b - total c))*(x b-c b)) - 16*variance (fun b => x b-c b) := by
  simp only [disc, total, variance, Fin.sum_univ_three]
  ring

theorem row_remainder (x c : Triple) (r r₀ : ℝ) (hr : r^2 = disc x) (hc : r₀^2 = disc c)
    (hn : r₀ ≠ 0) (hs : r₀+r ≠ 0) :
    let s₀ := (1 + 2*total c - r₀)/6
    let v := fun b => x b-c b
    (1 + 2*total x - r)/6 =
      s₀ + (∑ b, (2*(4*c b - total c - s₀)/r₀)*v b) +
        (16*variance v + (disc x-disc c)^2/(r₀+r)^2)/(12*r₀) := by
  let s₀ := (1 + 2*total c - r₀)/6
  let v := fun b => x b-c b
  have hd : (disc x-disc c)^2/(r₀+r)^2 = (r-r₀)^2 := by
    rw [← hr, ← hc]
    apply (div_eq_iff (pow_ne_zero 2 hs)).2
    ring
  have hl : (∑ b, (2*(4*c b - total c - s₀)/r₀)*v b) * (12*r₀) =
      24 * ∑ b, (4*c b - total c - s₀)*v b := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    field_simp [hn]
    ring
  change _ = s₀ + (∑ b, (2*(4*c b - total c - s₀)/r₀)*v b) +
    (16*variance v + (disc x-disc c)^2/(r₀+r)^2)/(12*r₀)
  have hden : 12*r₀ ≠ 0 := mul_ne_zero (by norm_num) hn
  apply mul_right_cancel₀ hden
  rw [hd, add_mul, add_mul, div_mul_cancel₀ _ hden, hl]
  simp only [s₀, v, disc, total, variance, Fin.sum_univ_three] at hr hc ⊢
  linear_combination hc - hr

def left (e : Fin 6) : Fin 4 := if e < 3 then 0 else if e < 5 then 1 else 2
def right (e : Fin 6) : Fin 4 := if e = 0 then 1 else if e = 1 ∨ e = 3 then 2 else 3

def edge (P : FaceMatrix) (e : Fin 6) := P (left e) (right e)

theorem edge_sum (f : Fin 4 → Fin 4 → ℝ) :
    (∑ e, f (left e) (right e)) = f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  rw [Fin.sum_univ_six]
  rfl

theorem gram_pairs (u v : V) : G u v =
    ∑ e, (u (left e) - u (right e)) * (v (left e) - v (right e)) := by
  rw [edge_sum (fun a b => (u a-u b)*(v a-v b))]
  simp only [G, Fin.sum_univ_four]
  ring

theorem gram_diff (u v : V) :
    G (fun b => u b - v b) (fun b => u b - v b) = G u u + G v v - 2 * G u v := by
  simp only [G, Fin.sum_univ_four]
  ring

theorem distance {P : FaceMatrix} (hd : Diag P) (i j : Fin 4) (hf : F P i j = 0)
    (hi : P i i ≠ 0) (hj : P j j ≠ 0) :
    G (fun b => P i b - P j b) (fun b => P i b - P j b) =
      (P i j - P i i)^2 / P i i + (P i j - P j j)^2 / P j j +
        P i j * (P i j - P i i) * (P i j - P j j) / (P i i * P j j) := by
  rw [gram_diff]
  change N P i i + N P j j - 2 * N P i j = _
  rw [hd i, hd j]
  unfold F prod coeff at hf
  field_simp [hi, hj]
  linear_combination -hf

noncomputable def avg (x c : ℝ) := (x+c)/2

noncomputable def bar (X C : FaceMatrix) : FaceMatrix := Matrix.of fun i j => avg (X i j) (C i j)

noncomputable def mixedCoeff (X C : FaceMatrix) (i j : Fin 4) :=
  N X i j + N C i j - 3 * bar X C i j

noncomputable def slope (X C : FaceMatrix) (i j : Fin 4) :=
  (X i j)^2 + X i j * C i j + (C i j)^2 - 3 * avg (prod X i j) (prod C i j)

theorem gram_secant (X C : FaceMatrix) (i j : Fin 4) :
    N X i j - N C i j =
      (∑ b, Z (bar X C) j b * (X i b - C i b)) +
       ∑ b, Z (bar X C) i b * (X j b - C j b) := by
  simp only [N, G, Z, bar, avg, of_apply, Fin.sum_univ_four]
  ring

theorem diagonal_secant {X C : FaceMatrix} (hx : Diag X) (hc : Diag C) (i : Fin 4) :
    avg (h X i) (h C i) * (X i i - C i i) =
      2 * ∑ b ∈ Finset.univ.erase i, Z (bar X C) i b * (X i b - C i b) := by
  have hn := gram_secant X C i i
  rw [hx i, hc i] at hn
  have hh : avg (h X i) (h C i) = 1 - 2 * Z (bar X C) i i := by
    simp only [h, T, Z, bar, of_apply, avg, Fin.sum_univ_four]
    ring
  have hs := Finset.sum_erase_add Finset.univ
    (fun b => Z (bar X C) i b * (X i b - C i b)) (Finset.mem_univ i)
  rw [hh]
  linear_combination hn - 2*hs

theorem residual_secant (X C : FaceMatrix) (i j : Fin 4) :
    F X i j - F C i j =
      mixedCoeff X C i j *
        (avg (X i i) (C i i) * (X j j - C j j) + avg (X j j) (C j j) * (X i i - C i i)) +
      2 * (avg (prod X i j) (prod C i j) * (N X i j - N C i j)) +
      slope X C i j * (X i j - C i j) := by
  simp only [F, coeff, mixedCoeff, slope, prod, bar, of_apply, avg]
  ring

noncomputable def incident (i : Fin 4) (g : V) (e : Fin 6) : ℝ :=
  if left e = i then g (right e) else if right e = i then g (left e) else 0

theorem sum_incident (D : FaceMatrix) (hs : Dᵀ = D) (i : Fin 4) (g : V) :
    (∑ b, g b * D i b) = g i * D i i + ∑ e, incident i g e * edge D e := by
  have rev (a b : Fin 4) : D b a = D a b := congrFun (congrFun hs a) b
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rw [Fin.sum_univ_four, Fin.sum_univ_six]
  rcases cases with rfl | rfl | rfl | rfl
  · change _ = g 0*D 0 0 + (g 1*D 0 1 + g 2*D 0 2 + g 3*D 0 3 + 0*D 1 2 + 0*D 1 3 + 0*D 2 3)
    ring
  · change _ = g 1*D 1 1 + (g 0*D 0 1 + 0*D 0 2 + 0*D 0 3 + g 2*D 1 2 + g 3*D 1 3 + 0*D 2 3)
    rw [rev 0 1]; ring
  · change _ = g 2*D 2 2 + (0*D 0 1 + g 0*D 0 2 + 0*D 0 3 + g 1*D 1 2 + 0*D 1 3 + g 3*D 2 3)
    rw [rev 0 2, rev 1 2]; ring
  · change _ = g 3*D 3 3 + (0*D 0 1 + 0*D 0 2 + g 0*D 0 3 + 0*D 1 2 + g 1*D 1 3 + g 2*D 2 3)
    rw [rev 0 3, rev 1 3, rev 2 3]; ring

noncomputable def ds (X C : FaceMatrix) (i : Fin 4) (e : Fin 6) :=
  2 * incident i (Z (bar X C) i) e / avg (h X i) (h C i)

theorem diagonal_six {X C : FaceMatrix} (hx : Diag X) (hc : Diag C)
    (hs : (X-C)ᵀ = X-C) (hh : ∀ i, avg (h X i) (h C i) ≠ 0) (i : Fin 4) :
    (X-C) i i = ∑ e, ds X C i e * edge (X-C) e := by
  have he := diagonal_secant hx hc i
  have ha := Finset.sum_erase_add Finset.univ
    (fun b => Z (bar X C) i b * (X-C) i b) (Finset.mem_univ i)
  rw [sum_incident (X-C) hs i] at ha
  apply mul_right_cancel₀ (hh i)
  rw [Finset.sum_mul]
  calc
    _ = 2 * ∑ e, incident i (Z (bar X C) i) e * edge (X-C) e := by
      change avg (h X i) (h C i) * (X-C) i i =
        2 * ∑ b ∈ Finset.univ.erase i, Z (bar X C) i b * (X-C) i b at he
      linear_combination he + 2*ha
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      unfold ds
      field_simp [hh i]

noncomputable def dn (X C : FaceMatrix) (i j : Fin 4) (e : Fin 6) :=
  Z (bar X C) j i * ds X C i e + Z (bar X C) i j * ds X C j e +
  incident i (Z (bar X C) j) e + incident j (Z (bar X C) i) e

theorem gram_six {X C : FaceMatrix} (hx : Diag X) (hc : Diag C)
    (hs : (X-C)ᵀ = X-C) (hh : ∀ i, avg (h X i) (h C i) ≠ 0) (i j : Fin 4) :
    N X i j - N C i j = ∑ e, dn X C i j e * edge (X-C) e := by
  have he := gram_secant X C i j
  change _ = (∑ b, Z (bar X C) j b * (X-C) i b) + ∑ b, Z (bar X C) i b * (X-C) j b at he
  rw [he, sum_incident (X-C) hs i, sum_incident (X-C) hs j,
    diagonal_six hx hc hs hh i, diagonal_six hx hc hs hh j]
  simp only [dn, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

noncomputable def J (X C : FaceMatrix) (e k : Fin 6) : ℝ :=
  let i := left e
  let j := right e
  mixedCoeff X C i j *
    (avg (X i i) (C i i) * ds X C j k + avg (X j j) (C j j) * ds X C i k) +
  2 * (avg (prod X i j) (prod C i j) * dn X C i j k) +
  (if k = e then slope X C i j else 0)

theorem six_secant {X C : FaceMatrix} (hx : Diag X) (hc : Diag C)
    (sx : Xᵀ = X) (sc : Cᵀ = C) (hh : ∀ i, avg (h X i) (h C i) ≠ 0) (e : Fin 6) :
    F X (left e) (right e) - F C (left e) (right e) =
      ∑ k, J X C e k * (edge X k - edge C k) := by
  have hs : (X-C)ᵀ = X-C := by rw [transpose_sub, sx, sc]
  let i := left e
  let j := right e
  have di := diagonal_six hx hc hs hh i
  have dj := diagonal_six hx hc hs hh j
  change X i i - C i i = _ at di
  change X j j - C j j = _ at dj
  change F X i j - F C i j = ∑ k, J X C e k * edge (X-C) k
  rw [residual_secant, di, dj, gram_six hx hc hs hh]
  simp only [J, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, i, j, edge, Matrix.sub_apply]

theorem root_row {X C : FaceMatrix} (hx : Diag X) (hc : Diag C)
    (sx : Xᵀ = X) (sc : Cᵀ = C) (hh : ∀ i, avg (h X i) (h C i) ≠ 0)
    (hf : ∀ i j, F X i j = 0) (e : Fin 6) :
    F C (left e) (right e) + ∑ k, J X C e k * (edge X k - edge C k) = 0 := by
  have he := six_secant hx hc sx sc hh e
  rw [hf] at he
  linarith only [he]

noncomputable def t (K : FaceMatrix) (i j b : Fin 4) := (K i b - K j b) / (K i j - 1)

noncomputable def dividedCoeff (p r : ℝ) := (3 - p^2 - p*r - r^2)/2

theorem divided_ends {K : FaceMatrix} (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (i j : Fin 4) (hq : K i j ≠ 1) : t K i j i = -1 ∧ t K i j j = 1 := by
  have sym : K j i = K i j := congrFun (congrFun hs i) j
  constructor <;> simp only [t, hd, sym] <;> apply (div_eq_iff (sub_ne_zero.mpr hq)).2 <;> ring

theorem divided_bounds {K : FaceMatrix} (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (ht : ∀ i j k, i ≠ j → j ≠ k → K i k - 1 ≤ (K i j - 1) + (K j k - 1))
    (i j : Fin 4) (hij : i ≠ j) (hq : 1 < K i j) (b : Fin 4) :
    -1 ≤ t K i j b ∧ t K i j b ≤ 1 := by
  obtain ⟨hi, hj⟩ := divided_ends hs hd i j hq.ne'
  by_cases hbi : b = i
  · subst b; rw [hi]; norm_num
  by_cases hbj : b = j
  · subst b; rw [hj]; norm_num
  have hij' : K j i = K i j := congrFun (congrFun hs i) j
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr hq)).2
    linarith only [ht j i b hij.symm (Ne.symm hbi), hij']
  · apply (div_le_iff₀ (sub_pos.mpr hq)).2
    linarith only [ht i j b hij (Ne.symm hbj)]

private theorem original_row {K : FaceMatrix} {d : V} (hs : Kᵀ = K) (he : GramEq K d)
    (a i : Fin 4) : (∑ b, Z (scaled K d) a b * (K i b * d b)) = d a * phi (K a i) := by
  calc
    _ = d a * N (K * diagonal d) a i := by
      simp only [N, of_apply, G, Z, scaled_apply, mul_diagonal, Fin.sum_univ_four]
      ring
    _ = _ := by rw [row_normal hs he]; rfl

theorem divided_difference {K : FaceMatrix} {d : V} (hs : Kᵀ = K) (he : GramEq K d)
    (i j : Fin 4) (hq : K i j ≠ 1) (a : Fin 4) :
    (∑ b, Z (scaled K d) a b * (d b * t K i j b)) =
      d a * (phi (K a i) - phi (K a j)) / (K i j - 1) := by
  have hn := sub_ne_zero.mpr hq
  apply (eq_div_iff hn).2
  rw [Finset.sum_mul]
  calc
    _ = ∑ b, (Z (scaled K d) a b * (K i b * d b) - Z (scaled K d) a b * (K j b * d b)) := by
      apply Finset.sum_congr rfl
      intro b _
      unfold t
      field_simp [hn]
    _ = _ := by rw [Finset.sum_sub_distrib, original_row hs he, original_row hs he]; ring

theorem divided_rows {K : FaceMatrix} {d : V} (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (he : GramEq K d) (i j : Fin 4) (hq : K i j ≠ 1) (a : Fin 4) :
    (∑ b, Z (scaled K d) a b * (d b * t K i j b)) =
      if a = i then d i * ((K i j - 1) * (K i j + 2) / 2)
      else if a = j then -(d j * ((K i j - 1) * (K i j + 2) / 2))
      else d a * dividedCoeff (K a i) (K a j) * t K i j a := by
  have sym (p r : Fin 4) : K r p = K p r := congrFun (congrFun hs p) r
  rw [divided_difference hs he i j hq]
  by_cases ha : a = i
  · subst a
    rw [if_pos rfl, hd]
    unfold phi
    field_simp [sub_ne_zero.mpr hq]
    ring
  rw [if_neg ha]
  by_cases hb : a = j
  · subst a
    rw [if_pos rfl, hd, sym i j]
    unfold phi
    field_simp [sub_ne_zero.mpr hq]
    ring
  rw [if_neg hb]
  unfold phi dividedCoeff t
  rw [sym a i, sym a j]
  ring

theorem divided_norm {K : FaceMatrix} {d : V} (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (he : GramEq K d) (i j : Fin 4) (hq : K i j ≠ 1) :
    let v := fun b => d b * t K i j b
    (∑ e, (v (left e) - v (right e))^2) = K i j + 2 := by
  let v := fun b => d b * t K i j b
  let R := K * diagonal d
  have hv (b : Fin 4) : (K i j - 1) * v b = R i b - R j b := by
    simp only [v, R, t, mul_diagonal]
    field_simp [sub_ne_zero.mpr hq]
  have hn : (K i j - 1)^2 * G v v = G (fun b => R i b - R j b) (fun b => R i b - R j b) := by
    simp_rw [← hv]
    simp only [G, Fin.sum_univ_four]
    ring
  rw [gram_diff] at hn
  change _ = N R i i + N R j j - 2 * N R i j at hn
  change _ = N (K * diagonal d) i i + N (K * diagonal d) j j - 2 * N (K * diagonal d) i j at hn
  rw [row_normal hs he] at hn
  simp only [normalGram, of_apply, hd] at hn
  have hvn : G v v = K i j + 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hq))
    linear_combination hn
  rw [gram_pairs] at hvn
  simpa only [sq] using hvn

end OMA.MorleySecant
end
