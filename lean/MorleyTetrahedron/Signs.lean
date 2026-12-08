import MorleyTetrahedron.Reflection

/-! Sign conventions for the 3 x 4 kernel minors. -/

section
namespace OMA.Morley.Signs

abbrev Rows := Fin 3 → Fin 4 → ℝ

noncomputable def minor3 (r : Rows) (a b c : Fin 4) : ℝ :=
  (r 1 a * r 2 b - r 1 b * r 2 a) * r 0 c +
  (r 2 a * r 0 b - r 2 b * r 0 a) * r 1 c +
  (r 0 a * r 1 b - r 0 b * r 1 a) * r 2 c

noncomputable def cof (r : Rows) : Fin 4 → ℝ :=
  ![minor3 r 1 2 3, -minor3 r 0 2 3, minor3 r 0 1 3, -minor3 r 0 1 2]

private theorem null_minor (r : Rows) (z : Fin 4 → ℝ)
    (hr : ∀ i, ∑ j, r i j * z j = 0) (a b : Fin 4) :
    ∑ j, minor3 r a b j * z j = 0 := by
  calc
    _ = (r 1 a * r 2 b - r 1 b * r 2 a) * (∑ j, r 0 j * z j) +
        (r 2 a * r 0 b - r 2 b * r 0 a) * (∑ j, r 1 j * z j) +
        (r 0 a * r 1 b - r 0 b * r 1 a) * (∑ j, r 2 j * z j) := by
          simp only [minor3, Fin.sum_univ_four]
          ring
    _ = 0 := by rw [hr 0, hr 1, hr 2]; ring

theorem proportional (r : Rows) (z : Fin 4 → ℝ) (hr : ∀ i, ∑ j, r i j * z j = 0)
    (j : Fin 4) : cof r j * z 3 = cof r 3 * z j := by
  have h12 := null_minor r z hr 1 2
  have h02 := null_minor r z hr 0 2
  have h01 := null_minor r z hr 0 1
  simp only [Fin.sum_univ_four, minor3] at h12 h02 h01
  fin_cases j
  · change minor3 r 1 2 3 * z 3 = -(minor3 r 0 1 2) * z 0
    unfold minor3
    linear_combination h12
  · change -(minor3 r 0 2 3) * z 3 = -(minor3 r 0 1 2) * z 1
    unfold minor3
    linear_combination -h02
  · change minor3 r 0 1 3 * z 3 = -(minor3 r 0 1 2) * z 2
    unfold minor3
    linear_combination h01
  · rfl

theorem same_sign (r : Rows) (z : Fin 4 → ℝ) (hz : ∀ j, 0 < z j)
    (hr : ∀ i, ∑ j, r i j * z j = 0) (a b : Fin 4) :
    0 ≤ cof r a * cof r b := by
  have h : cof r a * cof r b * (z 3 * z 3) =
      (cof r 3 * cof r 3) * (z a * z b) := by
    calc
      _ = (cof r a * z 3) * (cof r b * z 3) := by ring
      _ = _ := by rw [proportional r z hr a, proportional r z hr b]; ring
  have hpos : 0 < z 3 * z 3 := mul_pos (hz 3) (hz 3)
  apply nonneg_of_mul_nonneg_left _ hpos
  rw [h]
  exact mul_nonneg (mul_self_nonneg _) (mul_pos (hz a) (hz b)).le

end OMA.Morley.Signs
end
