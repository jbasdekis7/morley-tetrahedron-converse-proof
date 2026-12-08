import MorleyTetrahedron.Partial

/-! Exact-type check and axiom audit for the kernel-replayed start cells. -/

open OMA.Morley

example : (∀ k ∈ CompactLP.rootHeaders.flatMap Geometry.Seeds.keys, k ∉ Starts.verifiedKeys →
    Orbit.CellGoal (PacketLeaf.bins k)) → type_of% @_root_.OMA.S_arxiv_2609_06553.main :=
  Starts.conjecture_of_remaining

#print axioms OMA.Morley.Starts.verified_cells
#print axioms OMA.Morley.Starts.verifiedKeys_length
#print axioms OMA.Morley.Starts.conjecture_of_remaining
