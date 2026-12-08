import MorleyTetrahedron.Orbit

/-! Interval test that two opposite reflection determinants are nonzero on a box. -/

section
namespace OMA.Morley.Reflected
open OMA.S_arxiv_2609_06553 OMA.Morley.Cover

inductive Expr where
  | var (i : Fin 10)
  | const (n : ℤ)
  | plus (a b : Expr)
  | minus (a b : Expr)
  | times (a b : Expr)
  | sc (n : ℤ) (a : Expr)
  | half (a : Expr)
  | sq (a : Expr)

instance : Add Expr := ⟨.plus⟩
instance : Sub Expr := ⟨.minus⟩
instance : Mul Expr := ⟨.times⟩

noncomputable def eval (v : Fin 10 → ℝ) : Expr → ℝ
  | .var i => v i
  | .const n => n
  | .plus a b => eval v a + eval v b
  | .minus a b => eval v a - eval v b
  | .times a b => eval v a * eval v b
  | .sc n a => n * eval v a
  | .half a => eval v a / 2
  | .sq a => eval v a ^ 2

def enclosure (v : Fin 10 → Dyadic.I) : Expr → Dyadic.I
  | .var i => v i
  | .const n => Dyadic.scalar n
  | .plus a b => Dyadic.add (enclosure v a) (enclosure v b)
  | .minus a b => Dyadic.sub (enclosure v a) (enclosure v b)
  | .times a b => Dyadic.mul (enclosure v a) (enclosure v b)
  | .sc n a => Dyadic.scale n (enclosure v a)
  | .half a => Dyadic.divInt (enclosure v a) 2
  | .sq a => Dyadic.sq (enclosure v a)

theorem enclosed {v : Fin 10 → ℝ} {b : Fin 10 → Dyadic.I}
    (h : ∀ i, Dyadic.Mem (b i) (v i)) (e : Expr) : Dyadic.Mem (enclosure b e) (eval v e) := by
  induction e with
  | var i => exact h i
  | const n => exact Dyadic.mem_scalar n
  | plus _ _ ha hb => exact Dyadic.mem_add ha hb
  | minus _ _ ha hb => exact Dyadic.mem_sub ha hb
  | times _ _ ha hb => exact Dyadic.mem_mul ha hb
  | sc n _ ha => exact Dyadic.mem_scale n ha
  | half _ ha => exact Dyadic.mem_divInt ha 2 (by decide)
  | sq _ ha => exact Dyadic.mem_sq ha

@[simp] theorem eval_add (v : Fin 10 → ℝ) (a b : Expr) :
    eval v (a + b) = eval v a + eval v b := rfl

@[simp] theorem eval_sub (v : Fin 10 → ℝ) (a b : Expr) :
    eval v (a - b) = eval v a - eval v b := rfl

@[simp] theorem eval_mul (v : Fin 10 → ℝ) (a b : Expr) :
    eval v (a*b) = eval v a * eval v b := rfl

def rows : Matrix (Fin 3) (Fin 3) Expr :=
  let p := Expr.var 0
  let q := Expr.var 5
  let m := Expr.half (.const 1 + p)
  let h := Expr.half (p - .const 1)
  let a := Expr.half (.var 1 + .var 3)
  let x := Expr.half (.var 1 - .var 3)
  let b := Expr.half (.var 2 + .var 4)
  let y := Expr.half (.var 2 - .var 4)
  let t := Expr.half (.var 6 + .var 7)
  let w := Expr.half (.var 6 - .var 7)
  let u := Expr.var 8
  let v := Expr.var 9
  let ht := Expr.sc 8 (h*t)
  let f := fun s U V mult : Expr => .sc 2 h * (U+V-.sc 2 s) - ht*mult
  let g := fun s U V : Expr => u*(.sc 3 U-V-.sc 2 s)
  let k := fun s U V : Expr => v*(.sc 3 V-U-.sc 2 s)
  let s0 := m*t
  let s1 := a*t+x*w
  let s2 := b*t+y*w
  let v0 := f s0 (a*u) (b*v) m
  let v1 := g s0 (a*u) (b*v)
  let v2 := k s0 (a*u) (b*v)
  let w0 := f s1 u (q*v) a
  let w1 := g s1 u (q*v) - (ht*t + .half (.const 3 - .sc 3 (.sq a) - .sq x))
  let w2 := k s1 u (q*v)
  let z0 := f s2 (q*u) v b
  let z1 := g s2 (q*u) v
  let z2 := k s2 (q*u) v - (ht*t + .half (.const 3 - .sc 3 (.sq b) - .sq y))
  !![v0, v1, v2; w0, w1, w2; z0, z1, z2]

def detExpr (m : Matrix (Fin 3) (Fin 3) Expr) : Expr :=
  m 0 0*(m 1 1*m 2 2-m 1 2*m 2 1) +
  m 0 1*(m 1 2*m 2 0-m 1 0*m 2 2) +
  m 0 2*(m 1 0*m 2 1-m 1 1*m 2 0)

def expression : Expr := detExpr rows

theorem eval_det (v : Fin 10 → ℝ) (m : Matrix (Fin 3) (Fin 3) Expr) :
    eval v (detExpr m) = ((m.map (eval v))).det := by
  simp [detExpr, Matrix.det_fin_three]
  ring

def entries (K : FaceMatrix) (d : V) : Fin 10 → ℝ :=
  ![K 0 1, K 0 2, K 0 3, K 1 2, K 1 3, K 2 3, d 0, d 1, d 2, d 3]

theorem value_det (K : FaceMatrix) (d : V) :
    eval (entries K d) expression = (reflectionMatrix K d 1).det := by
  rw [expression, eval_det]
  congr 1
  ext i j
  have e0 : entries K d 0 = K 0 1 := rfl
  have e1 : entries K d 1 = K 0 2 := rfl
  have e2 : entries K d 2 = K 0 3 := rfl
  have e3 : entries K d 3 = K 1 2 := rfl
  have e4 : entries K d 4 = K 1 3 := rfl
  have e5 : entries K d 5 = K 2 3 := rfl
  have e6 : entries K d 6 = d 0 := rfl
  have e7 : entries K d 7 = d 1 := rfl
  have e8 : entries K d 8 = d 2 := rfl
  have e9 : entries K d 9 = d 3 := rfl
  fin_cases i <;> fin_cases j <;>
    norm_num [rows, eval, reflectionMatrix, Matrix.map_apply, Matrix.cons_val_two,
      e0, e1, e2, e3, e4, e5, e6, e7, e8, e9] <;> ring

theorem det_ne {K : FaceMatrix} {d : V} {b : Fin 10 → Dyadic.I}
    (hb : ∀ i, Dyadic.Mem (b i) (entries K d i))
    (hn : Dyadic.disjoint (enclosure b expression) (Dyadic.scalar 0) = true) :
    (reflectionMatrix K d 1).det ≠ 0 := by
  intro hz
  have h := enclosed hb expression
  rw [value_det, hz] at h
  have h0 : Dyadic.Mem (Dyadic.scalar 0) (0 : ℝ) := by simpa using Dyadic.mem_scalar 0
  rw [Dyadic.not_disjoint h h0] at hn
  contradiction

def input (Q : Fin 4 → Fin 4 → Dyadic.I) (D : Fin 4 → Dyadic.I) (π : P) :
    Fin 10 → Dyadic.I :=
  ![Q (π 0) (π 1), Q (π 0) (π 2), Q (π 0) (π 3), Q (π 1) (π 2),
    Q (π 1) (π 3), Q (π 2) (π 3), D (π 0), D (π 1), D (π 2), D (π 3)]

def excludesZero (Q : Fin 4 → Fin 4 → Dyadic.I) (D : Fin 4 → Dyadic.I) (π : P) : Bool :=
  Dyadic.disjoint (enclosure (input Q D π) expression) (Dyadic.scalar 0)

theorem pair_ne {K : FaceMatrix} {d : V} {Q : Fin 4 → Fin 4 → Dyadic.I}
    {D : Fin 4 → Dyadic.I} (hQ : ∀ i j, Dyadic.Mem (Q i j) (K i j))
    (hD : ∀ i, Dyadic.Mem (D i) (d i)) (π : P) (hn : excludesZero Q D π = true) :
    pairDet K d 1 π ≠ 0 := by
  apply det_ne (b := input Q D π) _ hn
  intro i
  fin_cases i <;> first | exact hQ _ _ | exact hD _

def opposite (π : P) : P := ((Equiv.swap 0 2).trans (Equiv.swap 1 3)).trans π

def choices : List P := [1, Equiv.swap 1 2, (Equiv.swap 1 3).trans (Equiv.swap 1 2)]

def forces (Q : Fin 4 → Fin 4 → Dyadic.I) (D : Fin 4 → Dyadic.I) : Bool :=
  choices.any fun π => excludesZero Q D π && excludesZero Q D (opposite π)

theorem forces_sound {K : FaceMatrix} {d : V} {Q : Fin 4 → Fin 4 → Dyadic.I}
    {D : Fin 4 → Dyadic.I} (hs : K.transpose = K) (hd : ∀ i, K i i = 1)
    (he : GramEquation K d) (hQ : ∀ i j, Dyadic.Mem (Q i j) (K i j))
    (hD : ∀ i, Dyadic.Mem (D i) (d i)) (hf : forces Q D = true) : Cross K := by
  obtain ⟨π, _, hπ⟩ := List.any_eq_true.mp hf
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hπ
  apply cross_of_two hs hd he π (opposite π) _ _ _ _ (pair_ne hQ hD π h₁)
    (pair_ne hQ hD (opposite π) h₂)
  all_goals apply congrArg π; decide

end OMA.Morley.Reflected
end
