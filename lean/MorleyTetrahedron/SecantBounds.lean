import MorleyTetrahedron.Linear

/-! Integer enclosures of the six secant rows. -/

section

namespace OMA.Morley.SecantBounds
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553 Matrix

abbrev Boxes := Fin 4 → Fin 4 → I
abbrev Heights := Fin 4 → I
abbrev Edges := Fin 6 → I
abbrev Columns := Fin 4 → Fin 6 → I
abbrev first := OMA.MorleySecant.left
abbrev last := OMA.MorleySecant.right

def Contains (a : Boxes) (P : FaceMatrix) := ∀ i j, Mem (a i j) (P i j)

private def tab {n : ℕ} {α : Type} (f : Fin n → α) : Fin n → α :=
  let a := Vector.ofFn f
  fun i => a[i.val]

private theorem tab_apply {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) :
    tab f i = f i := by simp [tab]

def slot (a b : Fin 4) : Fin 6 :=
  let i := min a b
  let j := max a b
  if i = 0 then (if j = 1 then 0 else if j = 2 then 1 else 2)
  else if i = 1 then (if j = 2 then 3 else 4) else 5

theorem slot_order : ∀ e : Fin 6, first e < last e ∧ slot (first e) (last e) = e ∧
    slot (last e) (first e) = e := by decide

private theorem slot_covers : ∀ a b : Fin 4, a ≠ b →
    (first (slot a b) = a ∧ last (slot a b) = b) ∨
    (first (slot a b) = b ∧ last (slot a b) = a) := by decide

def assemble (x : Edges) (s : Heights) : Boxes :=
  tab fun i => tab fun j => if i = j then s i else x (slot i j)

theorem assemble_mem {P : FaceMatrix} (hs : Pᵀ = P) {x : Edges} {s : Heights}
    (hx : ∀ e, Mem (x e) (edge P e)) (hd : ∀ i, Mem (s i) (P i i)) : Contains (assemble x s) P := by
  intro i j
  simp only [assemble, tab_apply]
  by_cases h : i = j
  · subst j; rw [if_pos rfl]; exact hd i
  rw [if_neg h]
  have hh := hx (slot i j)
  change Mem _ (P (first (slot i j)) (last (slot i j))) at hh
  obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ := slot_covers i j h
  · simpa only [ha, hb] using hh
  · have ht : P j i = P i j := congrFun (congrFun hs i) j
    simpa only [ha, hb, ht] using hh

def average (a b : I) := divInt (add a b) 2

private theorem mem_average {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) :
    Mem (average a b) (avg x y) := mem_divInt (mem_add ha hb) 2 (by decide)

def middle (x c : Boxes) : Boxes := tab fun i => tab fun j => average (x i j) (c i j)

private theorem middle_mem {x c : Boxes} {X C : FaceMatrix} (hx : Contains x X) (hc : Contains c C) :
    Contains (middle x c) (bar X C) := by
  intro i j
  simpa only [middle, tab_apply, bar, of_apply] using mem_average (hx i j) (hc i j)

def sum3 (f : Fin 3 → I) := add (add (f 0) (f 1)) (f 2)

def sum6 (f : Fin 6 → I) :=
  add (add (add (add (add (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)

private theorem mem_sum3 {f : Fin 3 → I} {t : Fin 3 → ℝ} (ht : ∀ k, Mem (f k) (t k)) :
    Mem (sum3 f) (∑ k, t k) := by
  rw [Fin.sum_univ_three]
  exact mem_add (mem_add (ht 0) (ht 1)) (ht 2)

private theorem mem_sum6 {f : Fin 6 → I} {t : Fin 6 → ℝ} (ht : ∀ k, Mem (f k) (t k)) :
    Mem (sum6 f) (∑ k, t k) := by
  rw [Fin.sum_univ_six]
  exact mem_add (mem_add (mem_add (mem_add (mem_add (ht 0) (ht 1)) (ht 2)) (ht 3)) (ht 4)) (ht 5)

def gram (x : Boxes) (i j : Fin 4) : I :=
  sum6 fun e => mul (sub (x i (first e)) (x i (last e))) (sub (x j (first e)) (x j (last e)))

theorem gram_mem {x : Boxes} {P : FaceMatrix} (hx : Contains x P) (i j : Fin 4) :
    Mem (gram x i j) (N P i j) := by
  change Mem _ (G (P i) (P j))
  rw [gram_pairs]
  exact mem_sum6 fun e => mem_mul (mem_sub (hx i _) (hx i _)) (mem_sub (hx j _) (hx j _))

def centered (v : Boxes) : Boxes :=
  tab fun i => tab fun b => sum3 fun k => sub (v i b) (v i (b.succAbove k))

theorem centered_mem {v : Boxes} {V : FaceMatrix} (hv : Contains v V) (i b : Fin 4) :
    Mem (centered v i b) (Z V i b) := by
  have hh := mem_sum3 (fun k : Fin 3 => mem_sub (hv i b) (hv i (b.succAbove k)))
  have he : (∑ k : Fin 3, (V i b - V i (b.succAbove k))) = Z V i b := by
    rw [Z, Fin.sum_univ_succAbove (V i) b]
    simp only [Fin.sum_univ_three]
    ring
  simpa only [centered, tab_apply, ← he] using hh

def pick {α : Type} (i : Fin 4) (g : Fin 4 → α) (e : Fin 6) (zero : α) : α :=
  if first e = i then g (last e) else if last e = i then g (first e) else zero

private theorem zero_mem : Mem (scalar 0) 0 := by simpa only [Int.cast_zero] using mem_scalar 0

private theorem pick_mem {z : Fin 4 → I} {f : Fin 4 → ℝ} (hz : ∀ b, Mem (z b) (f b))
    (i : Fin 4) (e : Fin 6) : Mem (pick i z e (scalar 0)) (incident i f e) := by
  by_cases h : first e = i
  · simpa only [pick, incident, if_pos h] using hz (last e)
  by_cases k : last e = i
  · simpa only [pick, incident, if_neg h, if_pos k] using hz (first e)
  · simpa only [pick, incident, if_neg h, if_neg k] using zero_mem

def meanHeight (hx hc : Heights) : Heights := tab fun i => average (hx i) (hc i)

def heightOK (hx hc : Heights) : Bool := decide (∀ i, 0 < (meanHeight hx hc i).lo)

def diagonalCols (z : Boxes) (q : Heights) : Columns :=
  tab fun i => tab fun k =>
    pick i (fun b => divPositive (scale 2 (z i b)) (q i)) k (scalar 0)

private theorem diagonalCols_mem {X C : FaceMatrix} {z : Boxes} {q : Heights}
    (hz : ∀ i b, Mem (z i b) (Z (bar X C) i b))
    (hq : ∀ i, Mem (q i) (avg (h X i) (h C i))) (hp : ∀ i, 0 < (q i).lo)
    (i : Fin 4) (k : Fin 6) : Mem (diagonalCols z q i k) (ds X C i k) := by
  simp only [diagonalCols, tab_apply, pick, ds, incident]
  by_cases hl : first k = i
  · rw [if_pos hl, if_pos hl]
    exact mem_divPositive (mem_scale 2 (hz i _)) (hq i) (hp i)
  rw [if_neg hl, if_neg hl]
  by_cases hr : last k = i
  · rw [if_pos hr, if_pos hr]
    exact mem_divPositive (mem_scale 2 (hz i _)) (hq i) (hp i)
  · simpa only [if_neg hr, mul_zero, zero_div] using zero_mem

def gramCol (z : Boxes) (d : Columns) (i j : Fin 4) (k : Fin 6) : I :=
  add (add (add (mul (z j i) (d i k)) (mul (z i j) (d j k)))
    (pick i (z j) k (scalar 0))) (pick j (z i) k (scalar 0))

private theorem gramCol_mem {X C : FaceMatrix} {z : Boxes} {d : Columns}
    (hz : ∀ i b, Mem (z i b) (Z (bar X C) i b)) (hd : ∀ i k, Mem (d i k) (ds X C i k))
    (i j : Fin 4) (k : Fin 6) : Mem (gramCol z d i j k) (dn X C i j k) :=
  mem_add (mem_add (mem_add (mem_mul (hz j i) (hd i k)) (mem_mul (hz i j) (hd j k)))
    (pick_mem (hz j) i k)) (pick_mem (hz i) j k)

def row (x c v z : Boxes) (d : Columns) (e : Fin 6) : I × (Fin 6 → I) :=
  let i := first e
  let j := last e
  let cn := gram c i j
  let cp := mul (c i i) (c j j)
  let base := add (mul (c i j) (sq (c i j))) (mul cp (sub (scale 2 cn) (scale 3 (c i j))))
  let mixed := sub (add (gram x i j) cn) (scale 3 (v i j))
  let meanProd := average (mul (x i i) (x j j)) cp
  let slopeBox := sub (add (add (sq (x i j)) (mul (x i j) (c i j))) (sq (c i j))) (scale 3 meanProd)
  (base, tab fun k =>
    let dd := add (mul (v i i) (d j k)) (mul (v j j) (d i k))
    let jac := add (mul mixed dd) (scale 2 (mul meanProd (gramCol z d i j k)))
    if k = e then add jac slopeBox else jac)

private theorem row_mem {x c v z : Boxes} {d : Columns} {X C : FaceMatrix}
    (hx : Contains x X) (hc : Contains c C) (hv : Contains v (bar X C))
    (hz : ∀ i b, Mem (z i b) (Z (bar X C) i b)) (hd : ∀ i k, Mem (d i k) (ds X C i k))
    (e : Fin 6) : Mem (row x c v z d e).1 (F C (first e) (last e)) ∧
      ∀ k, Mem ((row x c v z d e).2 k) (J X C e k) := by
  let i := first e
  let j := last e
  have cn := gram_mem hc i j
  have cp := mem_mul (hc i i) (hc j j)
  have mixed := mem_sub (mem_add (gram_mem hx i j) cn) (mem_scale 3 (hv i j))
  have mp := mem_average (mem_mul (hx i i) (hx j j)) cp
  have sl := mem_sub (mem_add (mem_add (mem_sq (hx i j)) (mem_mul (hx i j) (hc i j)))
    (mem_sq (hc i j))) (mem_scale 3 mp)
  constructor
  · change Mem _ ((C i j)^3 + prod C i j * coeff C i j)
    rw [show (C i j)^3 = C i j * (C i j)^2 by ring]
    exact mem_add (mem_mul (hc i j) (mem_sq (hc i j)))
      (mem_mul cp (mem_sub (mem_scale 2 cn) (mem_scale 3 (hc i j))))
  · intro k
    have dd := mem_add (mem_mul (hv i i) (hd j k)) (mem_mul (hv j j) (hd i k))
    have jac := mem_add (mem_mul mixed dd) (mem_scale 2 (mem_mul mp (gramCol_mem hz hd i j k)))
    simp only [row, tab_apply, OMA.MorleySecant.J]
    by_cases he : k = e
    · rw [if_pos he, if_pos he]
      exact mem_add jac sl
    · rw [if_neg he, if_neg he, add_zero]
      exact jac

structure Bounds where
  base : Edges
  jac : Fin 6 → Edges

def evaluate (x c : Boxes) (xh ch : Heights) : Bounds :=
  let v := middle x c
  let z := centered v
  let d := diagonalCols z (meanHeight xh ch)
  let rows := tab (row x c v z d)
  ⟨fun e => (rows e).1, fun e => (rows e).2⟩

theorem evaluate_mem {x c : Boxes} {xh ch : Heights} {X C : FaceMatrix}
    (hx : Contains x X) (hc : Contains c C) (hxh : ∀ i, Mem (xh i) (h X i))
    (hch : ∀ i, Mem (ch i) (h C i)) (hg : heightOK xh ch = true) :
    (∀ e, Mem ((evaluate x c xh ch).base e) (F C (first e) (last e))) ∧
    (∀ e k, Mem ((evaluate x c xh ch).jac e k) (J X C e k)) := by
  have hv := middle_mem hx hc
  have hz := centered_mem hv
  have hh (i : Fin 4) : Mem (meanHeight xh ch i) (avg (h X i) (h C i)) := by
    simpa only [meanHeight, tab_apply] using mem_average (hxh i) (hch i)
  have hp : ∀ i, 0 < (meanHeight xh ch i).lo := of_decide_eq_true hg
  have hd := diagonalCols_mem hz hh hp
  have hr := row_mem hx hc hv hz hd
  constructor
  · intro e; simpa only [evaluate, tab_apply] using (hr e).1
  · intro e k; simpa only [evaluate, tab_apply] using (hr e).2 k

theorem affine {x c : Boxes} {xh ch : Heights} {X C : FaceMatrix}
    (hx : Contains x X) (hc : Contains c C) (hxh : ∀ i, Mem (xh i) (h X i))
    (hch : ∀ i, Mem (ch i) (h C i)) (hg : heightOK xh ch = true)
    (dx : Diag X) (dc : Diag C) (sx : Xᵀ = X) (sc : Cᵀ = C)
    (hf : ∀ i j, F X i j = 0) {v : Fin 6 → ℝ}
    (hv : ∀ k, v k = edge X k - edge C k) :
    let r := evaluate x c xh ch
    ∃ (b : Fin 6 → ℝ) (M : Fin 6 → Fin 6 → ℝ), (∀ i, Mem (r.base i) (b i)) ∧
      (∀ i k, Mem (r.jac i k) (M i k)) ∧ ∀ i, b i + ∑ k, M i k * v k = 0 := by
  obtain ⟨hb, hm⟩ := evaluate_mem hx hc hxh hch hg
  refine ⟨fun e => F C (first e) (last e), J X C, hb, hm, ?_⟩
  have hh (i : Fin 4) : avg (h X i) (h C i) ≠ 0 := by
    have he : Mem (meanHeight xh ch i) (avg (h X i) (h C i)) := by
      simpa only [meanHeight, tab_apply] using mem_average (hxh i) (hch i)
    have hp : ∀ i, 0 < (meanHeight xh ch i).lo := of_decide_eq_true hg
    have hpos := (Int.cast_pos.mpr (hp i) : (0 : ℝ) < (meanHeight xh ch i).lo).trans_le he.1
    exact (pos_of_mul_pos_left hpos (Int.cast_nonneg (by decide : 0 ≤ U))).ne'
  intro i
  simpa only [hv] using root_row dx dc sx sc hh hf i

end OMA.Morley.SecantBounds
end
