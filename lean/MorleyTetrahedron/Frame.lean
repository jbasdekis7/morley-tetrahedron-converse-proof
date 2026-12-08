import MorleyTetrahedron.Basic

/-! Physical frame of a box: scales, angles and the first geometric screen. -/

section
namespace OMA.Morley.GeometryStep
open OMA.Morley.Dyadic OMA.S_arxiv_2609_06553 OMA.MorleySecant

def angles (q : Fin 6 → I) : SecantBounds.Boxes := SecantBounds.assemble q (fun _ => scalar 1)

def closes (P : SecantBounds.Boxes) (q : Fin 6 → I) (s D : Fin 4 → I) : Bool :=
  !Basic.basicOK P s || Reflected.forces (angles q) D || Divided.excludes_divided P q s

theorem closes_sound {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d)
    {P : SecantBounds.Boxes} {q : Fin 6 → I} {s D : Fin 4 → I}
    (hP : SecantBounds.Contains P (scaled K d))
    (hq : ∀ e, Mem (q e) (K (left e) (right e)))
    (hs : ∀ i, Mem (s i) (d i ^ 2)) (hd : ∀ i, Mem (D i) (d i))
    (accepted : closes P q s D = true) : Cover.Cross K := by
  have hbasic := Basic.basic_of_matrix_scales p hP hs
  have hdiv := Divided.physical_excludes_divided p hP hq hs
  have hrefl : Reflected.forces (angles q) D = true := by
    simpa only [closes, hbasic, hdiv, Bool.not_true, Bool.false_or, Bool.or_false] using accepted
  have hQ : SecantBounds.Contains (angles q) K := SecantBounds.assemble_mem p.symm hq
    (fun i => by rw [p.diag]; simpa using mem_scalar 1)
  exact Reflected.forces_sound p.symm p.diag p.gram hQ hd hrefl

end OMA.Morley.GeometryStep
end

section

namespace OMA.Morley.Frame
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553 Matrix

def sharpBounds : I := ⟨3*U/16, U/2⟩

theorem mem_sharpBounds {s : ℝ} : Mem sharpBounds s ↔ 3/16 ≤ s ∧ s ≤ 1/2 := by
  change (196608 : ℝ) ≤ s*1048576 ∧ s*1048576 ≤ 524288 ↔ _
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

def rowBox (x : SecantBounds.Edges) (i : Fin 4) : Row.Box :=
  fun k => x (SecantBounds.slot i (i.succAbove k))

private theorem incidence : ∀ (i : Fin 4) (k : Fin 3),
    let j := i.succAbove k
    let e := SecantBounds.slot i j
    (left e = i ∧ right e = j) ∨ (left e = j ∧ right e = i) := by decide

theorem rowBox_mem {x : SecantBounds.Edges} {X : FaceMatrix} (hs : Xᵀ = X)
    (hx : ∀ e, Mem (x e) (edge X e)) (i : Fin 4) : Row.BoxMem (rowBox x i) (others X i) := by
  intro k
  let j := i.succAbove k
  let e := SecantBounds.slot i j
  have hm : Mem (x e) (X (left e) (right e)) := hx e
  change Mem (x e) (X i j)
  have h : (left e = i ∧ right e = j) ∨ (left e = j ∧ right e = i) := incidence i k
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rwa [ha, hb] at hm
  · have hs' : X j i = X i j := congrFun (congrFun hs i) j
    rwa [ha, hb, hs'] at hm

private def collect {n : ℕ} {α : Type} (f : Fin n → Option α) : Option (Fin n → α) :=
  (Vector.ofFnM f).map fun v i => v[i.val]

private theorem collect_some {n : ℕ} {α : Type} {f : Fin n → Option α} {v : Fin n → α}
    (he : ∀ i, f i = some (v i)) : collect f = some v := by
  have h : f = fun i => (pure (v i) : Option α) := funext he
  rw [collect, h, Vector.ofFnM_pure]
  change some (fun i : Fin n => (Vector.ofFn v)[i.val]) = some v
  exact congrArg some (funext fun i => by simp)

def angle (x : SecantBounds.Edges) (s : SecantBounds.Heights) (e : Fin 6) : Option I :=
  let a := Basic.angleSquare (x e) (s (left e)) (s (right e))
  if Basic.domainOK a then some (Basic.angleBox a) else none

structure Data where
  P : SecantBounds.Boxes
  q : SecantBounds.Edges
  s : SecantBounds.Heights
  D : SecantBounds.Heights
  h : SecantBounds.Heights

private def roots (s : SecantBounds.Heights) : SecantBounds.Heights :=
  let a := Vector.ofFn fun i => Dyadic.sqrt (s i)
  fun i => a[i.val]

private def dataOf (x : SecantBounds.Edges) (r : Fin 4 → I × I) (q : SecantBounds.Edges) : Data :=
  let s := fun i => (r i).1
  ⟨SecantBounds.assemble x s, q, s, roots s, fun i => (r i).2⟩

def build (x : SecantBounds.Edges) : Option Data := do
  let r ← collect fun i => Row.diagonal (rowBox x i) sharpBounds
  let q ← collect (angle x fun i => (r i).1)
  return dataOf x r q

structure Encloses (f : Data) (K : FaceMatrix) (d : Fin 4 → ℝ) : Prop where
  matrix : SecantBounds.Contains f.P (scaled K d)
  angles : ∀ e, Mem (f.q e) (K (left e) (right e))
  squares : ∀ i, Mem (f.s i) (d i ^ 2)
  scales : ∀ i, Mem (f.D i) (d i)
  heights : ∀ i, Mem (f.h i) (h (scaled K d) i)
  heightLower : ∀ i, U ≤ (f.h i).lo

theorem build_sound {K : FaceMatrix} {S d : Fin 4 → ℝ} (phys : PhysicalData K S d)
    {x : SecantBounds.Edges} (hx : ∀ e, Mem (x e) (edge (scaled K d) e)) :
    ∃ f, build x = some f ∧ Encloses f K d := by
  have hsym := scaled_symm phys.symm d
  have hg := (physical_equations phys.symm phys.diag (show GramEq K d from phys.gram)).1
  have hm (i j : Fin 4) (hne : i ≠ j) : scaled K d i i < scaled K d i j := by
    rw [scaled_diag phys.diag, scaled_apply]
    exact (physical_diagonal_min phys i j hne).1
  have hb (i : Fin 4) : Mem sharpBounds (scaled K d i i) := by
    rw [scaled_diag phys.diag, mem_sharpBounds]
    have hbd := physical_square_bounds phys i
    exact ⟨hbd.1.le, hbd.2⟩
  have hr (i : Fin 4) := Row.physical_diagonal i (rowBox_mem hsym hx i) (hg i) (hm i) (hb i)
  choose r he hsv hh using hr
  let s : SecantBounds.Heights := fun i => (r i).1
  have hs (i : Fin 4) : Mem (s i) (d i^2) := by
    simpa only [s, scaled_diag phys.diag] using hsv i
  let a := fun e => Basic.angleSquare (x e) (s (left e)) (s (right e))
  let q := fun e => Basic.angleBox (a e)
  have hK (e : Fin 6) := phys.edges _ _ (SecantBounds.slot_order e).1.ne
  have ha (e : Fin 6) : Mem (a e) (K (left e) (right e)^2) := by
    apply Basic.mem_angleSquare _ (hs _) (hs _) (phys.scales _) (phys.scales _) (hK e)
    simpa only [edge, scaled_apply] using hx e
  have hq (e : Fin 6) : angle x s e = some (q e) := by
    change (if Basic.domainOK (a e) then some (q e) else none) = some (q e)
    simp only [Basic.domain_sound (ha e) (hK e), if_true]
  refine ⟨dataOf x r q, ?_, ?_⟩
  · rw [build, collect_some he]
    change (collect (angle x s)).bind (fun t => some (dataOf x r t)) = some (dataOf x r q)
    simp only [collect_some hq, Option.bind_some]
  · refine ⟨SecantBounds.assemble_mem hsym hx hsv, fun e => Basic.mem_angleBox (ha e) (hK e),
      hs, ?_, hh, fun i => Row.diagonal_root_lower (he i)⟩
    intro i
    change Mem (roots s i) (d i)
    simpa only [roots, Vector.getElem_ofFn] using
      mem_rootWitness (hs i) (phys.scales i).le (sqrt_ok (s i))

end OMA.Morley.Frame
end

section
namespace OMA.Morley.Orbit
open OMA.S_arxiv_2609_06553 OMA.MorleySecant

theorem endpoints_agree : ∀ e, ends e = (OMA.MorleySecant.left e, OMA.MorleySecant.right e) := by
  decide

theorem scaled_coordinates (K : FaceMatrix) (d : Fin 4 → ℝ) (e : Fin 6) :
    coordinates K d e = OMA.MorleySecant.edge (scaled K d) e := by
  simp only [coordinates, endpoints_agree, OMA.MorleySecant.edge, scaled_apply]

def firstCheck (x : Box) : Bool :=
  match Frame.build x with
  | none => true
  | some f => GeometryStep.closes f.P f.q f.s f.D

theorem firstCheck_sound {v : Fin 6 → Fin 8} {x : Box} (h : firstCheck x = true) :
    ¬ Bad v x := by
  rintro ⟨K,S,d,p,hbad,_,hx⟩
  have hg (e : Fin 6) : Dyadic.Mem (x e) (OMA.MorleySecant.edge (scaled K d) e) :=
    scaled_coordinates K d e ▸ hx e
  obtain ⟨f, hf, hm⟩ := Frame.build_sound p hg
  have hhit : GeometryStep.closes f.P f.q f.s f.D = true := by
    simpa only [firstCheck, hf] using h
  exact hbad (GeometryStep.closes_sound p hm.matrix hm.angles hm.squares hm.scales hhit)

end OMA.Morley.Orbit
end

section
namespace OMA.Morley.Orbit
open OMA.S_arxiv_2609_06553 OMA.Morley.Dyadic

def lexLE : (n : ℕ) → (Fin n → Fin 8) → (Fin n → Fin 8) → Bool
  | 0, _, _ => true
  | n+1, a, b =>
    if a 0 = b 0 then lexLE n (a ∘ Fin.succ) (b ∘ Fin.succ) else decide (a 0 ≤ b 0)

theorem lexLE_of (n : ℕ) (a b : Fin n → Fin 8)
    (h : ∀ i, (∀ j, j < i → a j = b j) → a i ≤ b i) : lexLE n a b = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h0 : a 0 = b 0
    · rw [lexLE, if_pos h0]
      apply ih
      intro i same
      apply h i.succ
      intro j hj
      cases j using Fin.cases with
      | zero => exact h0
      | succ j => exact same j (Fin.succ_lt_succ_iff.mp hj)
    · rw [lexLE, if_neg h0]
      exact decide_eq_true (h 0 (fun j hj => False.elim ((not_lt_of_ge (Fin.zero_le j)) hj)))

end OMA.Morley.Orbit
end
