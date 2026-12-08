import MorleyTetrahedron.Interface

/-! Start cells closed by one terminal test at the root, replayed in the kernel.

A triple `(k, op, code)` names a canonical start cell `k` (six octal digits, one bin per edge), the terminal
test `op` and its hint `code`. `passes` runs that test on the whole cell with the certified interval
predicates; `cell_of_passes` turns a successful run into the exclusion of the cell. -/

namespace OMA.Morley.Starts
open OMA.Morley.Orbit OMA.Morley.CompactLP

abbrev Entry := Nat × Nat × Nat

def passes (t : Entry) : Bool := physical ⟨t.1, []⟩ t.2.1 t.2.2

theorem cell_of_passes (t : Entry) (h : passes t = true) : CellGoal (PacketLeaf.bins t.1) :=
  no_bad_cell (physical_sound ⟨t.1, []⟩ t.2.1 t.2.2 h)

theorem cells_of_batch (ts : List Entry) (h : ts.all passes = true) :
    ∀ t ∈ ts, CellGoal (PacketLeaf.bins t.1) :=
  fun t ht => cell_of_passes t (List.all_eq_true.mp h t ht)

end OMA.Morley.Starts
