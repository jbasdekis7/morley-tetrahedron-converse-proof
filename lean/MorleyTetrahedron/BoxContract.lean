import MorleyTetrahedron.Frame

/-! Secant contraction of a six-edge box and its materialised tables. -/

section

namespace OMA.Morley.BoxContract
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553 Matrix

abbrev Box := Linear.Box
abbrev Heights := SecantBounds.Heights
abbrev Ticks := Linear.Vec ℤ

private def tab {n : ℕ} {α : Type} (f : Fin n → α) : Fin n → α :=
  let a := Vector.ofFn f
  fun i => a[i.val]

private theorem tab_apply {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) :
    tab f i = f i := by simp [tab]

def rowEdges {α : Type} (a : Fin 6 → α) (i : Fin 4) (b : Fin 3) :=
  a (SecantBounds.slot i (i.succAbove b))

def points (c : Ticks) : Box := fun k => point (c k)
noncomputable def centerValues (c : Ticks) (k : Fin 6) : ℝ := (c k : ℝ) / U

noncomputable def realCenter (c : Ticks) : FaceMatrix := Matrix.of fun i j =>
  if i = j then Row.value (rowEdges (centerValues c) i) else centerValues c (SecantBounds.slot i j)

theorem center_symm (c : Ticks) : (realCenter c)ᵀ = realCenter c := by
  ext i j
  simp only [realCenter, transpose_apply, of_apply]
  by_cases h : i = j
  · subst j; rfl
  · rw [if_neg (Ne.symm h), if_neg h]
    simp only [SecantBounds.slot, min_comm j i, max_comm j i]

theorem center_edge (c : Ticks) (k : Fin 6) : edge (realCenter c) k = centerValues c k := by
  obtain ⟨hlt, heq, _⟩ := SecantBounds.slot_order k
  change (if SecantBounds.first k = SecantBounds.last k then _ else _) = _
  rw [if_neg hlt.ne, heq]

private theorem center_diag (c : Ticks) (i : Fin 4) :
    realCenter c i i = Row.value (rowEdges (centerValues c) i) := if_pos rfl

theorem center_others (c : Ticks) (i : Fin 4) :
    others (realCenter c) i = rowEdges (centerValues c) i := by
  funext k
  change (if i = i.succAbove k then _ else _) = _
  rw [if_neg (Fin.succAbove_ne i k).symm]
  rfl

theorem center_height (c : Ticks) (i : Fin 4) :
    h (realCenter c) i = Row.height (rowEdges (centerValues c) i) := by
  rw [h, off_total, center_others, center_diag]
  unfold Row.value Row.height rowValue
  ring

def centerOK (c : Ticks) : Bool := decide (∀ i, Row.centerOK (rowEdges (points c) i) = true)

def centerRows (c : Ticks) : Fin 4 → I × I := tab fun i =>
  (Row.rowBasic (rowEdges (points c) i)).getD (scalar 0, scalar 0)

def centerBox (c : Ticks) (r : Fin 4 → I × I) : SecantBounds.Boxes :=
  SecantBounds.assemble (points c) fun i => (r i).1

theorem center_sound (c : Ticks) (ok : centerOK c = true) :
    Diag (realCenter c) ∧ SecantBounds.Contains (centerBox c (centerRows c)) (realCenter c) ∧
    (∀ i, Mem (centerRows c i).2 (h (realCenter c) i)) ∧ (∀ i, U ≤ (centerRows c i).2.lo) := by
  have guard : ∀ i, Row.centerOK (rowEdges (points c) i) = true := of_decide_eq_true ok
  have hm (i : Fin 4) : Row.BoxMem (rowEdges (points c) i) (rowEdges (centerValues c) i) :=
    fun k => mem_point _
  have feasible (i : Fin 4) := Row.center_feasible (hm i) (guard i)
  have re (i : Fin 4) :
      Row.rowBasic (rowEdges (points c) i) = some (centerRows c i) ∧
      Mem (centerRows c i).1 (realCenter c i i) ∧ Mem (centerRows c i).2 (h (realCenter c) i) := by
    obtain ⟨p, hp, hs, hh⟩ := (feasible i).2.2
    have eqp : centerRows c i = p := by simp only [centerRows, tab_apply, hp, Option.getD_some]
    rw [eqp, center_diag, center_height]
    exact ⟨hp, hs, hh⟩
  refine ⟨?_, SecantBounds.assemble_mem (center_symm c) ?_ (fun i => (re i).2.1),
    fun i => (re i).2.2, fun i => Row.rowBasic_root_lower (re i).1⟩
  · intro i
    rw [Row.matrix_gramDiag, center_others, center_diag]
    exact (feasible i).2.1
  · intro e
    rw [center_edge]
    exact mem_point _

structure Physical (x : Box) (s xh : Heights) (P : FaceMatrix) : Prop where
  symm : Pᵀ = P
  diag : Diag P
  mixed : ∀ i j, F P i j = 0
  edges : ∀ e, Mem (x e) (edge P e)
  squares : ∀ i, Mem (s i) (P i i)
  heights : ∀ i, Mem (xh i) (h P i)

theorem of_frame {K : FaceMatrix} {S d : Fin 4 → ℝ} (phys : PhysicalData K S d)
    {x : Box} (hx : Dyadic.BoxMem x (edge (scaled K d))) {f : Frame.Data} (hf : Frame.Encloses f K d) :
    Physical x f.s f.h (scaled K d) := by
  have he := physical_equations phys.symm phys.diag (show GramEq K d from phys.gram)
  exact ⟨scaled_symm phys.symm d, he.1, he.2, hx,
    fun i => (scaled_diag phys.diag d i).symm ▸ hf.squares i, hf.heights⟩

structure Prepared where
  bounds : SecantBounds.Bounds
  center : SecantBounds.Boxes
  heights : Heights

def prepare (x : Box) (s xh : Heights) (c : Ticks) : Option Prepared :=
  if centerOK c then
    let rows := centerRows c
    let ch := fun i => (rows i).2
    if SecantBounds.heightOK xh ch then
      let C := centerBox c rows
      some ⟨SecantBounds.evaluate (SecantBounds.assemble x s) C xh ch, C, ch⟩
    else none
  else none

theorem prepare_admits {x : Box} {s xh : Heights} {P : FaceMatrix} (ph : Physical x s xh P)
    {c : Ticks} {p : Prepared} (hp : prepare x s xh c = some p) :
    Linear.Admits p.bounds.base p.bounds.jac (Linear.delta (edge P) c) := by
  unfold prepare at hp
  split at hp
  · rename_i hg
    dsimp only at hp
    split at hp
    · rename_i hheight
      cases hp
      obtain ⟨hd, hC, hh, _⟩ := center_sound c hg
      apply SecantBounds.affine (SecantBounds.assemble_mem ph.symm ph.edges ph.squares)
        hC ph.heights hh hheight ph.diag hd ph.symm (center_symm c) ph.mixed
      intro k
      rw [center_edge]
      rfl
    · contradiction
  · contradiction

def centerJac (c : SecantBounds.Boxes) (ch : Heights) : Linear.Mat I :=
  let z₀ := SecantBounds.centered c
  let z := tab fun i : Fin 4 =>
    let t := SecantBounds.sum3 fun k => c i (i.succAbove k)
    let r := add t (c i i)
    tab fun b : Fin 4 => inter (z₀ i b) (sub (scale 4 (c i b)) r)
  let d := SecantBounds.diagonalCols z ch
  tab fun e : Fin 6 =>
    let i := SecantBounds.first e
    let j := SecantBounds.last e
    let x := c i j
    let prod := mul (c i i) (c j j)
    let coeff := sub (scale 2 (SecantBounds.gram c i j)) (scale 3 x)
    let direct := scale 3 (sub (sq x) prod)
    tab fun k : Fin 6 =>
      let dd := add (mul (c i i) (d j k)) (mul (c j j) (d i k))
      let v := add (mul coeff dd) (scale 2 (mul prod (SecantBounds.gramCol z d i j k)))
      if e = k then add v direct else v

private def midPrepared (x : Box) (op : Option Prepared) : Linear.Result :=
  match op with
  | none => .keep x
  | some p => Linear.contractInteger p.bounds.base (centerJac p.center p.heights) p.bounds.jac x

def midpoint (x : Box) (s xh : Heights) : Linear.Result :=
  midPrepared x (prepare x s xh (Linear.centers x))

private def rawRow (b : SecantBounds.Bounds) (x : Box) (c : Ticks) (e : Fin 6) : Bool :=
  disjoint (Linear.accum (b.base e) (fun k => mul (b.jac e k) (sub (x k) (point (c k))))) (point 0)

private theorem raw_sound {x : Box} {s xh : Heights} {P : FaceMatrix} (ph : Physical x s xh P)
    {c : Ticks} {p : Prepared} (hp : prepare x s xh c = some p) (e : Fin 6) :
    rawRow p.bounds x c e = false := by
  obtain ⟨b, M, hb, hM, he⟩ := prepare_admits ph hp
  have hs := Linear.mem_accum (hb e) (fun k => mem_mul (hM e k) (mem_sub (ph.edges k) (mem_point (c k))))
  change Mem _ (b e + ∑ k, M e k * Linear.delta (edge P) c k) at hs
  rw [he] at hs
  exact not_disjoint hs (by simp [Mem, Raw, point])

end OMA.Morley.BoxContract
end

section
namespace OMA.Morley.Orbit
open OMA.Morley.Dyadic OMA.S_arxiv_2609_06553

def emptyBox (b : Box) : Bool := (List.finRange 6).any fun e => decide ((b e).hi < (b e).lo)

theorem false_of_impossible {z : Bool} (h : z = true → False) : z = false := by
  cases z <;> simp_all

theorem inhabited_box {b : Box} {x : Fin 6 → ℝ} (h : BoxMem b x) : emptyBox b = false := by
  apply false_of_impossible
  intro e
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp e
  exact (not_lt_of_ge (Int.cast_le.mp ((h i).1.trans (h i).2))) (of_decide_eq_true hi)

def different (b q : Box) : Bool := (List.finRange 6).any fun e => decide (b e ≠ q e)

def width (b : Box) (i : Fin 6) : ℤ := (b i).hi - (b i).lo

def longest (b : Box) : Fin 6 :=
  (List.finRange 6).foldl (fun i j => if width b i < width b j then j else i) 0

def splitAt (b : Box) (i : Fin 6) : Branch Box :=
  if width b i ≤ 1 then .unresolved else
    let m := midpoint (b i)
    .split (Function.update b i (Dyadic.left (b i) m)) (Function.update b i (Dyadic.right (b i) m))

def step (t : Box) : Branch Box :=
  if emptyBox t then .closed else
  match Frame.build t with
  | none => .closed
  | some f =>
    if GeometryStep.closes f.P f.q f.s f.D then .closed else
    match BoxContract.midpoint t f.s f.h with
    | .drop _ => .closed
    | .keep q => if different t q && firstCheck q then .closed else splitAt q (longest q)

end OMA.Morley.Orbit
end

section

namespace OMA.Morley.BoxReplay
open OMA.Morley.Dyadic OMA.Morley.BoxContract

abbrev Table (n m : ℕ) := Vector (Vector I m) n
abbrev Row := I × Vector I 6

def val {n : ℕ} {α : Type} (a : Vector α n) (i : Fin n) := a[i.val]
def pack {n m : ℕ} (f : Fin n → Fin m → I) : Table n m := Vector.ofFn fun i => Vector.ofFn (f i)
def entry {n m : ℕ} (a : Table n m) (i : Fin n) : Fin m → I := val (val a i)

private theorem val_ofFn {n : ℕ} {α : Type} (f : Fin n → α) : val (Vector.ofFn f) = f := by
  funext i; simp [val]

private theorem entry_pack {n m : ℕ} (f : Fin n → Fin m → I) : entry (pack f) = f := by
  funext i j; simp [pack, entry, val]

structure Layout where
  x : Table 4 4
  c : Table 4 4
  ch : Vector I 4
  v : Table 4 4
  z : Table 4 4
  d : Table 4 6

def layout (x c : SecantBounds.Boxes) (xh ch : Heights) : Layout :=
  let a := pack x
  let b := pack c
  let h := Vector.ofFn ch
  let v := pack (SecantBounds.middle (entry a) (entry b))
  let z := pack (SecantBounds.centered (entry v))
  let m := Vector.ofFn (SecantBounds.meanHeight xh (val h))
  ⟨a, b, h, v, z, pack (SecantBounds.diagonalCols (entry z) (val m))⟩

def selected (p : Layout) (e : Fin 6) : Row :=
  let r := SecantBounds.row (entry p.x) (entry p.c) (entry p.v) (entry p.z) (entry p.d) e
  (r.1, Vector.ofFn r.2)

def bounds (rows : Vector Row 6) : SecantBounds.Bounds :=
  ⟨fun e => (val rows e).1, fun e => val (val rows e).2⟩

private def cache {n : ℕ} {α : Type} (f : Fin n → α) : Fin n → α := val (Vector.ofFn f)
private theorem cache_eq {n : ℕ} {α : Type} (f : Fin n → α) : cache f = f := val_ofFn f

private def rowspec (x c : SecantBounds.Boxes) (xh ch : Heights) :=
  let v := SecantBounds.middle x c
  let z := SecantBounds.centered v
  SecantBounds.row x c v z (SecantBounds.diagonalCols z (SecantBounds.meanHeight xh ch))

theorem bounds_eq (x c : SecantBounds.Boxes) (xh ch : Heights) :
    bounds (Vector.ofFn (selected (layout x c xh ch))) = SecantBounds.evaluate x c xh ch := by
  change _ = SecantBounds.Bounds.mk (fun e => (cache (rowspec x c xh ch) e).1)
    (fun e => (cache (rowspec x c xh ch) e).2)
  simp only [bounds, val_ofFn, selected, layout, entry_pack, cache_eq, rowspec]

def load (x : Box) (s xh : Heights) (c : Ticks) : Option Layout :=
  if centerOK c then
    let rows := Vector.ofFn (centerRows c)
    let ch := Vector.ofFn fun i => (val rows i).2
    if SecantBounds.heightOK xh (val ch) then
      some (layout (SecantBounds.assemble x s) (centerBox c (val rows)) xh (val ch))
    else none
  else none

def view (p : Layout) : Prepared := ⟨bounds (Vector.ofFn (selected p)), entry p.c, val p.ch⟩

theorem view_load (x : Box) (s xh : Heights) (c : Ticks) :
    (load x s xh c).map view = prepare x s xh c := by
  have vl (a b : SecantBounds.Boxes) (u v : Heights) :
      view (layout a b u v) = ⟨SecantBounds.evaluate a b u v, b, v⟩ := by
    rw [view, bounds_eq]
    simp only [layout, entry_pack, val_ofFn]
  unfold load prepare
  simp only [val_ofFn]
  split
  · split <;> simp only [Option.map_some, Option.map_none, vl]
  · rfl

private def tight (c z : SecantBounds.Boxes) (i b : Fin 4) :=
  let t := SecantBounds.sum3 fun k => c i (i.succAbove k)
  inter (z i b) (sub (scale 4 (c i b)) (add t (c i i)))

private def proposalEntry (c z : SecantBounds.Boxes) (d : SecantBounds.Columns) (e k : Fin 6) :=
  let i := SecantBounds.first e
  let j := SecantBounds.last e
  let x := c i j
  let prod := mul (c i i) (c j j)
  let coeff := sub (scale 2 (SecantBounds.gram c i j)) (scale 3 x)
  let dd := add (mul (c i i) (d j k)) (mul (c j j) (d i k))
  let v := add (mul coeff dd) (scale 2 (mul prod (SecantBounds.gramCol z d i j k)))
  if e = k then add v (scale 3 (sub (sq x) prod)) else v

def proposal (c : Table 4 4) (ch : Vector I 4) : Table 6 6 :=
  let a := pack (SecantBounds.centered (entry c))
  let z := pack (tight (entry c) (entry a))
  let d := pack (SecantBounds.diagonalCols (entry z) (val ch))
  pack (proposalEntry (entry c) (entry z) (entry d))

private def finish (x : Box) (q : Option Layout) : Linear.Result :=
  match q with
  | none => .keep x
  | some p =>
    let b := bounds (Vector.ofFn (selected p))
    Linear.contractInteger b.base (entry (proposal p.c p.ch)) b.jac x

def midpoint (x : Box) (s xh : Heights) : Linear.Result :=
  finish x (load x s xh (Linear.centers x))

end OMA.Morley.BoxReplay
end
