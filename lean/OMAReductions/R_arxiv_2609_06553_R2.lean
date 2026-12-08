import OMAStatements.S_arxiv_2609_06553
import Mathlib.Tactic

/-! Quang Hung Tran, arXiv:2609.06553, Conjecture 8.5 (Gram matrix form).

With the positive scales `d` of the regular Morley condition, the six scaled entries `d i * K i j * d j`
(`i < j`) are invariant, as a set, under relabelling the four faces. This reduction splits the conjecture
by the size of the largest and of the smallest scaled entry. The four cases are stated separately; each
is the conjecture on one region of the scaled entries. The normalisation by positive scales follows
@Air-crypto's reduction R1 (PR #140275), and the bounds on scaled entries follow @kenja-b's board note #454383. -/

open Matrix
open OMA.S_arxiv_2609_06553

namespace OMA.R_arxiv_2609_06553_R2

/-- Every scaled off-diagonal entry is below 51/64. -/
def H1 : Prop :=
  ∀ (K : FaceMatrix), Kᵀ = K → (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    ∀ (S : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
    ∀ (d : Fin 4 → ℝ), (∀ i, 0 < d i) →
    normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
    (∀ i j, i < j → d i * K i j * d j < 51 / 64) →
    ∃ σ : Equiv.Perm (Fin 4),
      K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 3)

/-- The largest scaled off-diagonal entry lies in [51/64, 115/128). -/
def H2 : Prop :=
  ∀ (K : FaceMatrix), Kᵀ = K → (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    ∀ (S : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
    ∀ (d : Fin 4 → ℝ), (∀ i, 0 < d i) →
    normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
    (∃ i j, i < j ∧ 51 / 64 ≤ d i * K i j * d j) →
    (∀ i j, i < j → d i * K i j * d j < 115 / 128) →
    ∃ σ : Equiv.Perm (Fin 4),
      K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 3)

/-- The largest scaled entry is at least 115/128 and the smallest is below 89/128. -/
def H3 : Prop :=
  ∀ (K : FaceMatrix), Kᵀ = K → (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    ∀ (S : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
    ∀ (d : Fin 4 → ℝ), (∀ i, 0 < d i) →
    normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
    (∃ i j, i < j ∧ 115 / 128 ≤ d i * K i j * d j) →
    (∃ i j, i < j ∧ d i * K i j * d j < 89 / 128) →
    ∃ σ : Equiv.Perm (Fin 4),
      K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 3)

/-- The largest scaled entry is at least 115/128 and every scaled entry is at least 89/128. -/
def H4 : Prop :=
  ∀ (K : FaceMatrix), Kᵀ = K → (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    ∀ (S : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
    ∀ (d : Fin 4 → ℝ), (∀ i, 0 < d i) →
    normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
    (∃ i j, i < j ∧ 115 / 128 ≤ d i * K i j * d j) →
    (∀ i j, i < j → 89 / 128 ≤ d i * K i j * d j) →
    ∃ σ : Equiv.Perm (Fin 4),
      K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 3)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2609_06553.main := by
  intro h1 h2 h3 h4 K hs hd he H hp hr hk hreg
  obtain ⟨S, hS, hker⟩ := hk
  obtain ⟨d, hdp, hg⟩ := hreg
  by_cases a : ∀ i j : Fin 4, i < j → d i * K i j * d j < 51 / 64
  · exact h1 K hs hd he hp hr S hS hker d hdp hg a
  · have a' : ∃ i j : Fin 4, i < j ∧ 51 / 64 ≤ d i * K i j * d j := by
      by_contra n
      exact a fun i j hij => lt_of_not_ge fun h => n ⟨i, j, hij, h⟩
    by_cases b : ∀ i j : Fin 4, i < j → d i * K i j * d j < 115 / 128
    · exact h2 K hs hd he hp hr S hS hker d hdp hg a' b
    · have b' : ∃ i j : Fin 4, i < j ∧ 115 / 128 ≤ d i * K i j * d j := by
        by_contra n
        exact b fun i j hij => lt_of_not_ge fun h => n ⟨i, j, hij, h⟩
      by_cases c : ∃ i j : Fin 4, i < j ∧ d i * K i j * d j < 89 / 128
      · exact h3 K hs hd he hp hr S hS hker d hdp hg b' c
      · exact h4 K hs hd he hp hr S hS hker d hdp hg b' fun i j hij =>
          le_of_not_gt fun h => c ⟨i, j, hij, h⟩

end OMA.R_arxiv_2609_06553_R2
