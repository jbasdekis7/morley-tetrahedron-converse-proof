import MorleyTetrahedron.OrbitInventory

/-! The two interfaces between the Lean development and the finite computations.

* `conjecture_of_opposite_reflections`: the statement proved by the secant cover. For every admissible
  Gram matrix with its positive scales, some relabelling has two opposite reflection matrices with nonzero
  determinant. The reflection criterion follows @kenja-b's note #454383.
* `conjecture_of_cells`: the statement proved by a certificate over the 12,496 canonical start cells. -/

namespace OMA.Morley.Interface
open Matrix OMA.S_arxiv_2609_06553 OMA.Morley OMA.Morley.Cover OMA.Morley.Orbit

/-- What the secant cover establishes for every admissible input. -/
def OppositeReflections : Prop :=
  ∀ (K : FaceMatrix) (S d : Fin 4 → ℝ), PhysicalData K S d →
    ∃ π ρ : Equiv.Perm (Fin 4), ρ 0 = π 2 ∧ ρ 1 = π 3 ∧ ρ 2 = π 0 ∧ ρ 3 = π 1 ∧
      pairDet K d 1 π ≠ 0 ∧ pairDet K d 1 ρ ≠ 0

theorem conjecture_of_opposite_reflections (cover : OppositeReflections) :
    type_of% @_root_.OMA.S_arxiv_2609_06553.main := by
  intro K hs hd he H hp _ hkernel hreg
  obtain ⟨S, hw, hk⟩ := hkernel
  obtain ⟨d, hpos, hg⟩ := hreg
  obtain ⟨π, ρ, h0, h1, h2, h3, hπ, hρ⟩ := cover K S d ⟨hs, hd, he, hp, hw, hk, hpos, hg⟩
  exact cross_of_two hs hd hg π ρ h0 h1 h2 h3 hπ hρ

/-- The conjecture follows once every canonical start cell is excluded. -/
theorem conjecture_of_cells
    (cells : ∀ k ∈ OMA.Morley.CompactLP.rootHeaders.flatMap Geometry.Seeds.keys,
      CellGoal (PacketLeaf.bins k)) :
    type_of% @_root_.OMA.S_arxiv_2609_06553.main := by
  apply root_of_cells
  intro v hv
  obtain ⟨h, hh, hk⟩ := Geometry.Seeds.rootHeaders_cover v hv
  simpa only [PacketLeaf.bins_eq] using cells _ (List.mem_flatMap.mpr ⟨h, hh, hk⟩)

end OMA.Morley.Interface
