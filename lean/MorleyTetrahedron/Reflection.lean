import MorleyTetrahedron.Dyadic

/-! The reflection identity and the opposite-reflection exit.
The reflection criterion follows @kenja-b's note #454383; the Gram normalisation uses
@Air-crypto's reduction R1. -/

section

namespace OMA.Morley.Cover
open Matrix OMA.S_arxiv_2609_06553

abbrev V := Fin 4 → ℝ
abbrev P := Equiv.Perm (Fin 4)

def GramEquation (K : FaceMatrix) (d : V) : Prop :=
  normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K

def Cross (K : FaceMatrix) : Prop :=
  ∃ σ : P, K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧ K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
    K (σ 0) (σ 2) = K (σ 1) (σ 3)

theorem transpose_entry {K : FaceMatrix} (hs : Kᵀ = K) (i j : Fin 4) :
    K j i = K i j := congrFun (congrFun hs i) j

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

noncomputable def residualEntry (K : FaceMatrix) (d : V) (L : ℝ) (i j : Fin 4) :=
  form (row K d i) (row K d j) - L * ((3 * K i j - K i j ^ 3) / 2)

noncomputable def reflectionVector (K : FaceMatrix) (d : V) : Fin 3 → ℝ :=
  ![(d 0-d 1)/2, (K 0 2-K 1 2)/2, (K 0 3-K 1 3)/2]

noncomputable def reflectionMatrix (K : FaceMatrix) (d : V) (L : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let p := K 0 1
  let q := K 2 3
  let m := (1+p)/2
  let h := (p-1)/2
  let a := (K 0 2+K 1 2)/2
  let b := (K 0 3+K 1 3)/2
  let x := (K 0 2-K 1 2)/2
  let y := (K 0 3-K 1 3)/2
  let t := (d 0+d 1)/2
  let w := (d 0-d 1)/2
  let u := d 2
  let v := d 3
  let f := fun s A B : ℝ => -h*(4*s-2*A-2*B)
  let g := fun s A B : ℝ => u*(3*A-B-2*s)
  let k := fun s A B : ℝ => v*(3*B-A-2*s)
  let s := a*t+x*w
  let r := b*t+y*w
  !![f (m*t) (a*u) (b*v) - 8*h*t*m, g (m*t) (a*u) (b*v), k (m*t) (a*u) (b*v);
     f s u (q*v) - 8*h*t*a, g s u (q*v) - 8*h*t^2 - L*(3-3*a^2-x^2)/2, k s u (q*v);
     f r (q*u) v - 8*h*t*b, g r (q*u) v, k r (q*u) v - 8*h*t^2 - L*(3-3*b^2-y^2)/2]

theorem reflection_identity (K : FaceMatrix) (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (d : V) (L : ℝ) :
    (reflectionMatrix K d L).mulVec (reflectionVector K d) =
      ![(residualEntry K d L 0 0 - residualEntry K d L 1 1)/4,
        (residualEntry K d L 0 2 - residualEntry K d L 1 2)/2,
        (residualEntry K d L 0 3 - residualEntry K d L 1 3)/2] := by
  funext i
  fin_cases i <;>
    norm_num [reflectionMatrix, reflectionVector, residualEntry, form, row, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.cons_val_two, hd, transpose_entry hs 0 1,
      transpose_entry hs 0 2, transpose_entry hs 0 3, transpose_entry hs 1 2,
      transpose_entry hs 1 3, transpose_entry hs 2 3] <;> ring

theorem residual_relabel (K : FaceMatrix) (d : V) (L : ℝ) (π : P) (i j : Fin 4) :
    residualEntry (K.submatrix π π) (d ∘ π) L i j = residualEntry K d L (π i) (π j) := by
  simp only [residualEntry, form, row, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  rw [Equiv.sum_comp π (fun k => K (π i) k * d k * (K (π j) k * d k)),
      Equiv.sum_comp π (fun k => K (π i) k * d k), Equiv.sum_comp π (fun k => K (π j) k * d k)]

theorem reflection_kernel {K : FaceMatrix} {d : V} {L : ℝ} (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (he : ∀ i j, residualEntry K d L i j = 0) (π : P) :
    (reflectionMatrix (K.submatrix π π) (d ∘ π) L).mulVec
      (reflectionVector (K.submatrix π π) (d ∘ π)) = 0 := by
  have hk : (K.submatrix π π)ᵀ = K.submatrix π π := by
    ext i j; exact transpose_entry hs (π i) (π j)
  rw [reflection_identity _ hk (fun i => hd (π i))]
  simp only [residual_relabel, he, sub_self, zero_div]
  funext i; fin_cases i <;> rfl

noncomputable def pairDet (K : FaceMatrix) (d : V) (L : ℝ) (π : P) : ℝ :=
  (reflectionMatrix (K.submatrix π π) (d ∘ π) L).det

theorem reflection_equalities {K : FaceMatrix} {d : V} {L : ℝ} (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (he : ∀ i j, residualEntry K d L i j = 0)
    (π : P) (hn : pairDet K d L π ≠ 0) :
    d (π 0) = d (π 1) ∧ K (π 0) (π 2) = K (π 1) (π 2) ∧ K (π 0) (π 3) = K (π 1) (π 3) := by
  have hv : reflectionVector (K.submatrix π π) (d ∘ π) = 0 := by
    by_contra h
    exact hn (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, h, reflection_kernel hs hd he π⟩)
  have hw := congrFun hv (0 : Fin 3)
  have hx := congrFun hv (1 : Fin 3)
  have hy := congrFun hv (2 : Fin 3)
  change (d (π 0) - d (π 1))/2 = 0 at hw
  change (K (π 0) (π 2) - K (π 1) (π 2))/2 = 0 at hx
  change (K (π 0) (π 3) - K (π 1) (π 3))/2 = 0 at hy
  exact ⟨by linarith only [hw], by linarith only [hx], by linarith only [hy]⟩

/-- The complementary pair gives all four equalities using just the polynomial equations. -/
theorem opposite_reflections_pattern {K : FaceMatrix} {d : V} {L : ℝ} (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (he : ∀ i j, residualEntry K d L i j = 0)
    (π ρ : P) (h0 : ρ 0 = π 2) (h1 : ρ 1 = π 3) (h2 : ρ 2 = π 0) (h3 : ρ 3 = π 1)
    (hn : pairDet K d L π ≠ 0) (hn' : pairDet K d L ρ ≠ 0) : Cross K := by
  obtain ⟨_, hx, _⟩ := reflection_equalities hs hd he π hn
  obtain ⟨_, hu, hv⟩ := reflection_equalities hs hd he ρ hn'
  rw [h0, h1, h2, transpose_entry hs (π 0) (π 2), transpose_entry hs (π 0) (π 3)] at hu
  rw [h0, h1, h3, transpose_entry hs (π 1) (π 2), transpose_entry hs (π 1) (π 3)] at hv
  exact ⟨π, hu, hx, hx.trans hv⟩

theorem cross_of_two {K : FaceMatrix} {d : V} (hs : K.transpose = K)
    (hd : ∀ i, K i i = 1) (he : GramEquation K d) (π ρ : P)
    (h0 : ρ 0 = π 2) (h1 : ρ 1 = π 3) (h2 : ρ 2 = π 0) (h3 : ρ 3 = π 1)
    (hp : pairDet K d 1 π ≠ 0) (hq : pairDet K d 1 ρ ≠ 0) : Cross K := by
  apply opposite_reflections_pattern hs hd _ π ρ h0 h1 h2 h3 hp hq
  intro i j
  simp only [residualEntry, one_mul, ← gram_entry hs he i j, sub_self]

end OMA.Morley.Cover
end
