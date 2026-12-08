import MorleyTetrahedron.Interface
import OMAReductions.R_arxiv_2609_06553_R2
import Audit.Arithmetic

/-! Exact-type checks against the upstream statement, and the axiom audit. -/

open OMA.Morley

example : Interface.OppositeReflections → type_of% @_root_.OMA.S_arxiv_2609_06553.main :=
  Interface.conjecture_of_opposite_reflections

example : (∀ v, Orbit.MaxBin v → Orbit.CellGoal v) → type_of% @_root_.OMA.S_arxiv_2609_06553.main :=
  Orbit.root_of_cells

example : OMA.R_arxiv_2609_06553_R2.H1 → OMA.R_arxiv_2609_06553_R2.H2 → OMA.R_arxiv_2609_06553_R2.H3 →
    OMA.R_arxiv_2609_06553_R2.H4 → type_of% @_root_.OMA.S_arxiv_2609_06553.main :=
  OMA.R_arxiv_2609_06553_R2.main

#print axioms OMA.Morley.strict_triangle
#print axioms OMA.Morley.physical_edge_box
#print axioms OMA.Morley.Cover.reflection_identity
#print axioms OMA.Morley.Cover.opposite_reflections_pattern
#print axioms OMA.Morley.Orbit.root_of_cells
#print axioms OMA.Morley.ForestLeaf.checkLeaf_sound
#print axioms OMA.Morley.CompactLP.run_sound
#print axioms OMA.Morley.CompactLP.root
#print axioms OMA.Morley.Geometry.Seeds.rootHeaders_cover
#print axioms OMA.Morley.Interface.conjecture_of_opposite_reflections
#print axioms OMA.Morley.Interface.conjecture_of_cells
#print axioms OMA.R_arxiv_2609_06553_R2.main
#print axioms MorleyCoverAudit.Arithmetic.diagonal_discriminant
#print axioms MorleyCoverAudit.Arithmetic.discriminant_chord
#print axioms MorleyCoverAudit.Arithmetic.centered_radicand
#print axioms MorleyCoverAudit.Arithmetic.diagonal_secant
#print axioms MorleyCoverAudit.Arithmetic.residual_secant
