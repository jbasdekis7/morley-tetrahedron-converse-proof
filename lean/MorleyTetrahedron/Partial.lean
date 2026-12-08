import MorleyTetrahedron.Starts.Part00
import MorleyTetrahedron.Starts.Part01
import MorleyTetrahedron.Starts.Part02
import MorleyTetrahedron.Starts.Part03
import MorleyTetrahedron.Starts.Part04
import MorleyTetrahedron.Starts.Part05
import MorleyTetrahedron.Starts.Part06
import MorleyTetrahedron.Starts.Part07

/-! The start cells verified in the kernel, and the conjecture conditional on the remaining ones. -/

namespace OMA.Morley.Starts
open OMA.Morley.Orbit

/-- All batches of kernel-replayed start cells. -/
def verified : List (List Entry) := [Part00.batches, Part01.batches, Part02.batches, Part03.batches, Part04.batches, Part05.batches, Part06.batches, Part07.batches].flatten

theorem verified_batches : ∀ ts ∈ verified, ∀ t ∈ ts, CellGoal (PacketLeaf.bins t.1) := by
  have all : ∀ bs ∈ [Part00.batches, Part01.batches, Part02.batches, Part03.batches, Part04.batches, Part05.batches, Part06.batches, Part07.batches],
      ∀ ts ∈ bs, ∀ t ∈ ts, CellGoal (PacketLeaf.bins t.1) :=
    List.forall_mem_cons.mpr ⟨Part00.cells, List.forall_mem_cons.mpr ⟨Part01.cells, List.forall_mem_cons.mpr ⟨Part02.cells, List.forall_mem_cons.mpr ⟨Part03.cells, List.forall_mem_cons.mpr ⟨Part04.cells, List.forall_mem_cons.mpr ⟨Part05.cells, List.forall_mem_cons.mpr ⟨Part06.cells, List.forall_mem_cons.mpr ⟨Part07.cells, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  intro ts h
  obtain ⟨bs, hbs, hts⟩ := List.mem_flatten.mp h
  exact all bs hbs ts hts

/-- Keys of the verified start cells. -/
def verifiedKeys : List Nat := verified.flatten.map (·.1)

theorem verifiedKeys_length : verifiedKeys.length = 10356 := by decide +kernel

theorem verified_cells : ∀ k ∈ verifiedKeys, CellGoal (PacketLeaf.bins k) := by
  intro k hk
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
  obtain ⟨ts, hts, htt⟩ := List.mem_flatten.mp ht
  exact verified_batches ts hts t htt

/-- Tran's Conjecture 8.5 follows once the canonical start cells outside `verifiedKeys` are excluded. -/
theorem conjecture_of_remaining
    (rest : ∀ k ∈ OMA.Morley.CompactLP.rootHeaders.flatMap Geometry.Seeds.keys, k ∉ verifiedKeys →
      CellGoal (PacketLeaf.bins k)) :
    type_of% @_root_.OMA.S_arxiv_2609_06553.main := by
  classical
  apply Interface.conjecture_of_cells
  intro k hk
  by_cases h : k ∈ verifiedKeys
  · exact verified_cells k h
  · exact rest k hk h

end OMA.Morley.Starts
