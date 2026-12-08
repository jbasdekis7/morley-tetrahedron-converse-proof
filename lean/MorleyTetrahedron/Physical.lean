import OMAStatements.S_arxiv_2609_06553
import Mathlib

/-! Normalisation and physical bounds.
Quang Hung Tran, arXiv:2609.06553v3, Conjecture 8.5 (Gram matrix form).
The finite normalisation argument is adapted from @Air-crypto's merged reduction R1
(Left to Solve PR #140275, Apache-2.0). The pair and strict triangle estimates follow
@kenja-b's board note #454383. -/

section

open Matrix
open OMA.S_arxiv_2609_06553

namespace OMA.R_arxiv_2609_06553_R1

theorem scale_eq_of_kernel (K : FaceMatrix) (hs : Kᵀ = K)
    (S d : Fin 4 → ℝ)
    (hzero : (K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) -
      vecMulVec d d) * K).mulVec S = 0) :
    ∀ i, d i * (K.mulVec S) i = d 0 * (K.mulVec S) 0 := by
  let v := K.mulVec S
  let M := (4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d
  have hz : K.mulVec (M.mulVec v) = 0 := by
    simpa only [v, M, mulVec_mulVec, Matrix.mul_assoc] using hzero
  have he : v ⬝ᵥ (M.mulVec v) = 0 := by
    calc
      v ⬝ᵥ (M.mulVec v) = (M.mulVec v) ⬝ᵥ (Kᵀ.mulVec S) := by
        rw [hs]
        exact dotProduct_comm _ _
      _ = S ⬝ᵥ (K.mulVec (M.mulVec v)) := dotProduct_transpose_mulVec _ _ _
      _ = 0 := by rw [hz, dotProduct_zero]
  have energy :
      4 * (∑ i, (d i * v i) ^ 2) - (∑ i, d i * v i) ^ 2 = 0 := by
    simp only [M, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Fin.sum_univ_four] at he ⊢
    nlinarith
  simp only [Fin.sum_univ_four] at energy
  have s01 := sq_nonneg (d 0 * v 0 - d 1 * v 1)
  have s02 := sq_nonneg (d 0 * v 0 - d 2 * v 2)
  have s03 := sq_nonneg (d 0 * v 0 - d 3 * v 3)
  have s12 := sq_nonneg (d 1 * v 1 - d 2 * v 2)
  have s13 := sq_nonneg (d 1 * v 1 - d 3 * v 3)
  have s23 := sq_nonneg (d 2 * v 2 - d 3 * v 3)
  intro i
  change d i * v i = d 0 * v 0
  have hsq : (d i * v i - d 0 * v 0) ^ 2 = 0 := by
    fin_cases i
    · change (d 0 * v 0 - d 0 * v 0) ^ 2 = 0
      simp
    · change (d 1 * v 1 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
    · change (d 2 * v 2 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
    · change (d 3 * v 3 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
  by_contra h
  exact (pow_ne_zero 2 (sub_ne_zero.mpr h)) hsq

end OMA.R_arxiv_2609_06553_R1

namespace OMA.Morley
open Matrix OMA.S_arxiv_2609_06553

abbrev V := Fin 4 → ℝ

def GramEquation (K : FaceMatrix) (d : V) : Prop :=
  normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K

theorem transpose_entry {K : FaceMatrix} (hs : Kᵀ = K) (i j : Fin 4) :
    K j i = K i j := congrFun (congrFun hs i) j

theorem scale_eq_of_kernel (K : FaceMatrix) (hs : Kᵀ = K) (S d : V)
    (he : GramEquation K d) (hz : (normalGram K).mulVec S = 0) :
    ∀ i, d i * (K.mulVec S) i = d 0 * (K.mulVec S) 0 :=
  R_arxiv_2609_06553_R1.scale_eq_of_kernel K hs S d (he ▸ hz)

noncomputable def row (K : FaceMatrix) (d : V) (i : Fin 4) : V := fun l => K i l * d l

noncomputable def form (u v : V) : ℝ := 4 * (u ⬝ᵥ v) - (∑ k, u k) * ∑ k, v k

theorem gram_entry {K : FaceMatrix} {d : V} (hs : Kᵀ = K) (he : GramEquation K d)
    (i j : Fin 4) : (3 * K i j - K i j ^ 3) / 2 = form (row K d i) (row K d j) := by
  change normalGram K i j = _
  rw [he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, form, row,
    dotProduct, Fin.sum_univ_four]
  norm_num [Matrix.diagonal_apply, Fin.ext_iff]
  simp only [transpose_entry hs j 0, transpose_entry hs j 1,
    transpose_entry hs j 2, transpose_entry hs j 3]
  ring

theorem strict_triangle {K : FaceMatrix} (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) (hp : (normalGram K).PosSemidef)
    (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) :
    K i k - 1 < (K i j - 1) + (K j k - 1) := by
  let a := K i j - 1
  let b := K j k - 1
  let c := K i k - 1
  have ha : 0 < a := sub_pos.mpr (ho _ _ hij).1
  have hb : 0 < b := sub_pos.mpr (ho _ _ hjk).1
  let f : Fin 3 → Fin 4 := ![i,j,k]
  let t : Fin 3 → ℝ := ![b,-a-b,a]
  have h := (hp.submatrix f).dotProduct_mulVec_nonneg t
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.submatrix_apply,
    normalGram, Matrix.of_apply, Pi.star_apply, star_trivial, f, t,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    hd, transpose_entry hs i j, transpose_entry hs i k, transpose_entry hs j k] at h
  have hij' : K i j = 1 + a := by dsimp [a]; ring
  have hjk' : K j k = 1 + b := by dsimp [b]; ring
  have hik' : K i k = 1 + c := by dsimp [c]; ring
  rw [hij', hjk', hik'] at h
  change c < a + b
  by_contra! hn
  have hsq : (a+b)^2 ≤ c^2 := by gcongr
  have hmul : (a+b)^2 * (a+b+3) ≤ c^2 * (c+3) := by gcongr
  have hneg : 0 < a*b*(c^2*(c+3) - (a+b)*(a*(a+3)+b*(b+3))) := by
    apply mul_pos (mul_pos ha hb)
    nlinarith only [hmul, mul_pos (mul_pos ha hb) (add_pos ha hb)]
  nlinarith only [h, hneg]

end OMA.Morley


namespace OMA.Morley
open Matrix OMA.S_arxiv_2609_06553

structure PhysicalData (K : FaceMatrix) (S d : V) : Prop where
  symm : Kᵀ = K
  diag : ∀ i, K i i = 1
  edges : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2
  psd : (normalGram K).PosSemidef
  weights : ∀ i, 0 < S i
  kernel : (normalGram K).mulVec S = 0
  scales : ∀ i, 0 < d i
  gram : GramEquation K d

variable {K : FaceMatrix} {S d : V}

private theorem physical_entry (p : PhysicalData K S d) (i j : Fin 4) :
    1 ≤ K i j ∧ K i j < 2 := by
  by_cases h : i = j
  · subst j
    rw [p.diag]
    norm_num
  · exact ⟨(p.edges _ _ h).1.le, (p.edges _ _ h).2⟩

theorem physical_row_difference (p : PhysicalData K S d) (i j k : Fin 4) (hij : i ≠ j) :
    K j k - K i k ≤ K i j - 1 := by
  by_cases hik : i = k
  · subst k
    rw [p.diag, transpose_entry p.symm i j]
  · have h := strict_triangle p.symm p.diag p.edges p.psd j i k hij.symm hik
    rw [transpose_entry p.symm i j] at h
    linarith

private noncomputable def physicalSum (S f : V) : ℝ := ∑ k, f k * S k

private theorem physicalSum_pos (p : PhysicalData K S d) (f : V)
    (h : ∀ k, 0 ≤ f k) (h' : ∃ k, 0 < f k) : 0 < physicalSum S f := by
  obtain ⟨l, hl⟩ := h'
  exact Finset.sum_pos' (fun k _ => mul_nonneg (h k) (p.weights k).le)
    ⟨l, Finset.mem_univ l, mul_pos hl (p.weights l)⟩

private theorem physical_mean_pos (p : PhysicalData K S d) (i : Fin 4) :
    0 < (K.mulVec S) i :=
  Finset.sum_pos (fun k _ => mul_pos (zero_lt_one.trans_le (physical_entry p i k).1)
    (p.weights k)) Finset.univ_nonempty

private theorem physical_scale_transfer (p : PhysicalData K S d) (i j : Fin 4) {b : ℝ}
    (h : (K.mulVec S) j < b * (K.mulVec S) i) : d i < b * d j := by
  have hEq := scale_eq_of_kernel K p.symm S d p.gram p.kernel
  apply lt_of_mul_lt_mul_right (a := (K.mulVec S) i)
  · calc d i * (K.mulVec S) i = d j * (K.mulVec S) j := (hEq i).trans (hEq j).symm
         _ < d j * (b * (K.mulVec S) i) := mul_lt_mul_of_pos_left h (p.scales j)
         _ = (b * d j) * (K.mulVec S) i := by ring
  · exact (physical_mean_pos p i).le

theorem physical_scale_gap (p : PhysicalData K S d) (i j : Fin 4) (hij : i ≠ j) :
    d i < K i j * d j := by
  apply physical_scale_transfer p
  change (∑ k, K j k * S k) < K i j * ∑ k, K i k * S k
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro k _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (p.weights k).le
    have h := physical_row_difference p i j k hij
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr (p.edges i j hij).1.le)
      (sub_nonneg.mpr (physical_entry p i k).1)]
  · refine ⟨j, Finset.mem_univ j, ?_⟩
    rw [p.diag, ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (p.weights j)
    nlinarith only [(p.edges i j hij).1, sq_nonneg (K i j - 1)]

theorem physical_diagonal_min (p : PhysicalData K S d) (i j : Fin 4) (hij : i ≠ j) :
    d i ^ 2 < d i * K i j * d j ∧ d j ^ 2 < d i * K i j * d j := by
  have h := mul_lt_mul_of_pos_left (physical_scale_gap p i j hij) (p.scales i)
  have h' := mul_lt_mul_of_pos_left (physical_scale_gap p j i hij.symm) (p.scales j)
  rw [transpose_entry p.symm i j] at h'
  constructor <;> linarith only [h, h']

theorem physical_max_scale (p : PhysicalData K S d) :
    ∃ i, (∀ j, d j ≤ d i) ∧ 1 / 2 < d i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have hmax (j : Fin 4) := hi j (Finset.mem_univ j)
  refine ⟨i, hmax, ?_⟩
  let v := row K d i
  have hv (k : Fin 4) : d i ≤ v k ∧ v k < 2 * d i := by
    constructor
    · by_cases h : i = k
      · subst k
        simp [v, row, p.diag]
      · exact (physical_scale_gap p i k h).le
    · exact (mul_lt_mul_of_pos_right (physical_entry p i k).2 (p.scales k)).trans_le
        (by linarith only [hmax k])
  obtain ⟨l, hl⟩ := exists_ne i
  have hprod (k : Fin 4) : 0 ≤ (v k - d i) * (2 * d i - v k) :=
    mul_nonneg (sub_nonneg.mpr (hv k).1) (sub_nonneg.mpr (hv k).2.le)
  have hpos : 0 < ∑ k, (v k - d i) * (2 * d i - v k) := by
    apply Finset.sum_pos' (fun k _ => hprod k)
    exact ⟨l, Finset.mem_univ l, mul_pos (sub_pos.mpr (physical_scale_gap p i l hl.symm))
      (sub_pos.mpr (hv l).2)⟩
  have hnorm : form v v = 1 := by
    have h := gram_entry p.symm p.gram i i
    rw [p.diag] at h
    norm_num at h
    exact h.symm
  have hvar : form v v + 4 * (∑ k, (v k - d i) * (2 * d i - v k)) +
      ((∑ k, v k) - 6 * d i)^2 = 4 * d i^2 := by
    simp only [form, dotProduct, Fin.sum_univ_four]
    ring
  nlinarith only [hnorm, hvar, hpos, sq_nonneg ((∑ k, v k) - 6 * d i), p.scales i]

private theorem physical_cubic (p : PhysicalData K S d) (i : Fin 4) :
    physicalSum S (fun k => K i k ^ 3 - 3 * K i k) = 0 := by
  have h : (∑ k, ((3 * K i k - K i k ^ 3) / 2) * S k) = 0 := congrFun p.kernel i
  simp only [physicalSum, Fin.sum_univ_four] at h ⊢
  linear_combination -2 * h

private theorem physical_mean_bounds (p : PhysicalData K S d) (i : Fin 4) :
    (3 / 2) * (∑ k, S k) < (K.mulVec S) i ∧
    (K.mulVec S) i < Real.sqrt 3 * ∑ k, S k := by
  let a := K i
  obtain ⟨l, hl⟩ := exists_ne i
  have hr : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hr' : 1 < Real.sqrt 3 := by
    nlinarith only [hr, Real.sqrt_nonneg 3]
  have hL := physicalSum_pos p (fun k => (a k-1)*(2-a k)*(a k+3))
    (fun k => by
      have h := physical_entry p i k
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2.le))
        (by dsimp [a]; linarith only [h.1]))
    ⟨l, by
      have h := p.edges i l hl.symm
      exact mul_pos (mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2))
        (by dsimp [a]; linarith only [h.1])⟩
  let f := fun k => 6 * (Real.sqrt 3 - a k) + (a k^3 - 3*a k)
  have hf (k : Fin 4) : f k = (a k-Real.sqrt 3)^2 * (a k+2*Real.sqrt 3) := by
    calc f k = a k^3 - 3*a k*(Real.sqrt 3)^2 + 2*Real.sqrt 3*(Real.sqrt 3)^2 := by
           rw [hr]; dsimp [f]; ring
         _ = _ := by ring
  have hU := physicalSum_pos p f
    (fun k => by
      rw [hf]
      exact mul_nonneg (sq_nonneg _) (by dsimp [a]; linarith only [(physical_entry p i k).1, hr']))
    ⟨i, by
      rw [hf]
      dsimp [a]
      rw [p.diag]
      exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr'.ne)) (by linarith only [hr'])⟩
  have hC := physical_cubic p i
  simp only [f, a, physicalSum, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hL hU hC ⊢
  constructor <;> linarith only [hL, hU, hC]

theorem physical_global_ratio (p : PhysicalData K S d) (i j : Fin 4) :
    d i / d j < 2 / Real.sqrt 3 := by
  have hr : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hc : 2 / Real.sqrt 3 * (3 / 2) = Real.sqrt 3 := by
    field_simp
    nlinarith only [Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)]
  apply (div_lt_iff₀ (p.scales j)).mpr
  apply physical_scale_transfer p
  calc (K.mulVec S) j < Real.sqrt 3 * ∑ k, S k := (physical_mean_bounds p j).2
       _ = 2 / Real.sqrt 3 * ((3 / 2) * ∑ k, S k) := by rw [← mul_assoc, hc]
       _ < _ := mul_lt_mul_of_pos_left (physical_mean_bounds p i).1 (div_pos (by norm_num) hr)

theorem physical_global_ratio_sq (p : PhysicalData K S d) (i j : Fin 4) :
    3 * d i^2 < 4 * d j^2 := by
  have hr : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h := (div_lt_div_iff₀ (p.scales j) hr).mp (physical_global_ratio p i j)
  have hsq := mul_self_lt_mul_self (mul_nonneg (p.scales i).le hr.le) h
  calc 3 * d i^2 = (d i * Real.sqrt 3)*(d i * Real.sqrt 3) := by
         rw [show (d i * Real.sqrt 3)*(d i * Real.sqrt 3) = (Real.sqrt 3)^2 * d i^2 by ring,
           Real.sq_sqrt (by norm_num)]
       _ < _ := hsq
       _ = _ := by ring

theorem physical_scale_lower (p : PhysicalData K S d) (i : Fin 4) :
    Real.sqrt 3 / 4 < d i := by
  obtain ⟨m, _, hm⟩ := physical_max_scale p
  have hr : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h := (div_lt_div_iff₀ (p.scales i) hr).mp (physical_global_ratio p m i)
  linarith only [h, mul_lt_mul_of_pos_right hm hr]

private theorem physical_form_mix (u v : V) (a b : ℝ) :
    form (fun k => a*u k+b*v k) (fun k => a*u k+b*v k) =
      a^2 * form u u + b^2 * form v v + 2*a*b * form u v := by
  simp only [form, dotProduct, Fin.sum_univ_four]
  ring

private theorem physical_form_pair (v : V) (i j : Fin 4) (hij : i ≠ j) :
    2 * (v i - v j)^2 ≤ form v v := by
  let m := (∑ k, v k) / 4
  have hpair : (v i-m)^2 + (v j-m)^2 ≤ ∑ k, (v k-m)^2 := by
    calc _ = ∑ k ∈ ({i,j} : Finset (Fin 4)), (v k-m)^2 := by simp [hij]
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
           (fun _ _ _ => sq_nonneg _)
  have hsum : 4 * (∑ k, (v k-m)^2) = form v v := by
    simp only [m, form, dotProduct, Fin.sum_univ_four]
    ring
  nlinarith only [hsum, hpair, sq_nonneg (v i + v j - 2*m)]

theorem physical_ellipse (p : PhysicalData K S d) (i j : Fin 4) (hij : i ≠ j) :
    K i j ^ 2 + 8 * (d i^2 + d j^2 - d i * K i j * d j) ≤ 4 := by
  let q := K i j
  let t := -(q+1)*(2-q)*(d i+d j)
  let z := (q-1)*(q+2)*(d i-d j)
  let L := (2-q)*(d i+d j)^2 + (q+2)*(d i-d j)^2
  let w : V := fun k => (t+z)*row K d i k + (z-t)*row K d j k
  have hq : 1 < q ∧ q < 2 := p.edges i j hij
  have hL : 0 < L := add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr hq.2) (sq_pos_of_pos (add_pos (p.scales i) (p.scales j))))
    (mul_nonneg (by linarith only [hq.1]) (sq_nonneg _))
  have hfac : 0 < ((q-1)*(q+1))^2*L :=
    mul_pos (sq_pos_of_pos (mul_pos (sub_pos.mpr hq.1) (by linarith only [hq.1]))) hL
  have hc : w i-w j = ((q-1)*(q+1))*L := by
    simp only [w, row, p.diag, transpose_entry p.symm i j, one_mul]
    dsimp only [t, z, L, q]
    ring
  have hv : form w w = ((q-1)*(q+1))^2*(4-q^2)*L := by
    dsimp only [w]
    rw [physical_form_mix, ← gram_entry p.symm p.gram, ← gram_entry p.symm p.gram,
      ← gram_entry p.symm p.gram, p.diag, p.diag]
    dsimp only [t, z, L, q]
    ring
  have h := physical_form_pair w i j hij
  rw [hc, hv] at h
  have h' : ((q-1)*(q+1))^2*L*(2*L) ≤ ((q-1)*(q+1))^2*L*(4-q^2) := by
    linarith only [h]
  have h'' := le_of_mul_le_mul_left h' hfac
  dsimp only [L, q] at h''
  linarith only [h'']

theorem physical_square_bounds (p : PhysicalData K S d) (i : Fin 4) :
    3 / 16 < d i^2 ∧ d i^2 ≤ 1 / 2 := by
  constructor
  · have h := mul_self_lt_mul_self (by positivity : 0 ≤ Real.sqrt 3 / 4)
      (physical_scale_lower p i)
    nlinarith only [h, Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)]
  · obtain ⟨j, hj⟩ := exists_ne i
    let q := K i j
    have hq := p.edges i j hj.symm
    have hpos : 0 < 4-q^2 := by
      have h := mul_pos (sub_pos.mpr hq.2) (show 0 < 2 + K i j by linarith only [hq.1])
      dsimp [q]; linarith only [h]
    have h : (4-q^2)*(2*d i^2) ≤ (4-q^2)*1 := by
      dsimp [q]
      nlinarith only [physical_ellipse p i j hj.symm, sq_nonneg (2*d j - K i j*d i)]
    linarith only [le_of_mul_le_mul_left h hpos]

theorem physical_edge_box (p : PhysicalData K S d) (i j : Fin 4) (hij : i ≠ j) :
    3 / 16 < d i * K i j * d j ∧ d i * K i j * d j < 1 := by
  refine ⟨(physical_square_bounds p i).1.trans (physical_diagonal_min p i j hij).1, ?_⟩
  have h := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (p.edges i j hij).2 (p.scales i))
    (p.scales j)
  nlinarith only [h, (physical_square_bounds p i).2, (physical_square_bounds p j).2,
    sq_nonneg (d i-d j)]

end OMA.Morley
end
