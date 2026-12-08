import MorleyTetrahedron.Signs

/-! The 8-bin grid, its orbits under relabelling the four faces, and the reduction of the
conjecture to one canonical cell per orbit. -/

section
namespace OMA.Morley.Orbit

def Dom {α β : Type*} [LE β] (a b : α) : List (α → β) → Prop
  | [] => True
  | f :: rest => f b ≤ f a ∧ (f b = f a → Dom a b rest)

theorem exists_best {α β : Type*} [LinearOrder β] (fs : List (α → β))
    (s : Finset α) (hs : s.Nonempty) : ∃ a ∈ s, ∀ b ∈ s, Dom a b fs := by
  classical
  induction fs generalizing s with
  | nil =>
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, ha, fun _ _ => trivial⟩
  | cons f rest ih =>
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image f hs
    let t := s.filter (fun b => f b = f a)
    have ht : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    obtain ⟨c, hc, hbest⟩ := ih t ht
    obtain ⟨hcs, eqc⟩ := Finset.mem_filter.mp hc
    refine ⟨c, hcs, fun b hb => ⟨?_, ?_⟩⟩
    · rw [eqc]
      exact hmax b hb
    · intro eqb
      exact hbest b (Finset.mem_filter.mpr ⟨hb, eqb.trans eqc⟩)

def ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def edge (i j : Fin 4) : Fin 6 :=
  ![![0,0,1,2], ![0,0,3,4], ![1,3,0,5], ![2,4,5,0]] i j

theorem sorted_ends : ∀ e, (ends e).1 < (ends e).2 := by decide

theorem ends_edge : ∀ i j : Fin 4, i ≠ j →
    ends (edge i j) = (min i j, max i j) := by decide

abbrev Perm := Equiv.Perm (Fin 4)

def relabel (π : Perm) (e : Fin 6) := edge (π (ends e).1) (π (ends e).2)

def scores (bin : Fin 6 → ℕ) (x : Fin 6 → ℝ) : List (Perm → ℝ) :=
  List.ofFn (fun e : Fin 6 => fun π : Perm => (bin (relabel π e) : ℝ)) ++
  List.ofFn (fun e : Fin 6 => fun π : Perm => x (relabel π e))

theorem canonical (bin : Fin 6 → ℕ) (x : Fin 6 → ℝ) :
    ∃ π : Perm, ∀ τ : Perm, Dom π τ (scores bin x) := by
  classical
  obtain ⟨π, _, hπ⟩ := exists_best (scores bin x) Finset.univ Finset.univ_nonempty
  exact ⟨π, fun τ => hπ τ (Finset.mem_univ _)⟩

end OMA.Morley.Orbit
end

section
namespace OMA.Morley.Orbit
open OMA.Morley.Dyadic

def binBox (i : Fin 8) : I :=
  ⟨196608 + 106496*(i.val : ℤ), 303104 + 106496*(i.val : ℤ)⟩

theorem has_bin {x : ℝ} (hl : 3/16 ≤ x) (hu : x ≤ 1) : ∃ i : Fin 8, Mem (binBox i) x := by
  let t := (128*x-24)/13
  have ht : 0 ≤ t := by dsimp [t]; linarith only [hl]
  by_cases top : x = 1
  · subst x
    exact ⟨7, by norm_num [binBox, Mem, Raw, U]⟩
  · have ht8 : t < 8 := by dsimp [t]; linarith only [lt_of_le_of_ne hu top]
    let k := ⌊t⌋₊
    have hk : (k : ℝ) ≤ t := Nat.floor_le ht
    have hhi : t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hb : k < 8 := by exact_mod_cast hk.trans_lt ht8
    refine ⟨⟨k, hb⟩, ?_⟩
    change ((196608 + 106496*(k : ℤ) : ℤ) : ℝ) ≤ x * U ∧
      x * U ≤ ((303104 + 106496*(k : ℤ) : ℤ) : ℝ)
    push_cast
    dsimp [t] at hk hhi
    norm_num [U]
    constructor <;> linarith only [hk, hhi]

theorem edge_swap : ∀ i j, edge i j = edge j i := by decide

theorem relabel_trans (π τ : Perm) (e : Fin 6) :
    relabel π (relabel τ e) = relabel (τ.trans π) e := by
  have hn : τ (ends e).1 ≠ τ (ends e).2 :=
    fun h => (ne_of_lt (sorted_ends e)) (τ.injective h)
  simp only [relabel, ends_edge _ _ hn, Equiv.trans_apply]
  rcases le_total (τ (ends e).1) (τ (ends e).2) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, edge_swap]

theorem dom_index {α β : Type*} [LE β] (a b : α) (n : ℕ) :
    ∀ (f : Fin n → α → β) (tail : List (α → β)), Dom a b (List.ofFn f ++ tail) →
    ∀ i : Fin n, (∀ j, j < i → f j b = f j a) → f i b ≤ f i a := by
  induction n with
  | zero => intro _ _ _ i; exact Fin.elim0 i
  | succ n ih =>
    intro f tail h i pre
    rw [List.ofFn_succ] at h
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i =>
      exact ih (fun j => f j.succ) tail (h.2 (pre 0 (Nat.zero_lt_succ i.val))) i
        (fun j hj => pre j.succ (Fin.succ_lt_succ_iff.mpr hj))

theorem dom_tail {α β : Type*} [LE β] (a b : α) (n : ℕ) :
    ∀ (f : Fin n → α → β) (tail : List (α → β)), Dom a b (List.ofFn f ++ tail) →
    (∀ i, f i b = f i a) → Dom a b tail := by
  induction n with
  | zero => intro _ _ h _; simpa using h
  | succ n ih =>
    intro f tail h eqs
    rw [List.ofFn_succ] at h
    exact ih (fun j => f j.succ) tail (h.2 (eqs 0)) (fun j => eqs j.succ)

def MaxBin (v : Fin 6 → Fin 8) : Prop :=
  ∀ (τ : Perm) (i : Fin 6),
    (∀ j, j < i → v (relabel τ j) = v j) → v (relabel τ i) ≤ v i

def StableOrder (v : Fin 6 → Fin 8) (y : Fin 6 → ℝ) : Prop :=
  ∀ τ : Perm, (∀ j, v (relabel τ j) = v j) →
  ∀ i : Fin 6, (∀ j, j < i → relabel τ j = j) → y (relabel τ i) ≤ y i

theorem canonical_bins (x : Fin 6 → ℝ) (hb : ∀ e, 3/16 ≤ x e ∧ x e ≤ 1) :
    ∃ (π : Perm) (v : Fin 6 → Fin 8), MaxBin v ∧ StableOrder v (x ∘ relabel π) ∧
      ∀ e, Mem (binBox (v e)) (x (relabel π e)) := by
  classical
  choose bin hbin using fun e => has_bin (hb e).1 (hb e).2
  obtain ⟨π,hπ⟩ := canonical (fun e => (bin e).val) x
  let f := fun e : Fin 6 => fun p : Perm => ((bin (relabel p e)).val : ℝ)
  let g := fun e : Fin 6 => fun p : Perm => x (relabel p e)
  have best (τ : Perm) : Dom π (τ.trans π) (List.ofFn f ++ List.ofFn g) := hπ _
  refine ⟨π, bin ∘ relabel π, ?_, ?_, fun e => hbin _⟩
  · intro τ i hpre
    have eqs (j : Fin 6) (hj : j < i) : f j (τ.trans π) = f j π := by
      dsimp [f]
      rw [← relabel_trans]
      exact_mod_cast congrArg Fin.val (hpre j hj)
    have h := dom_index π (τ.trans π) 6 f (List.ofFn g) (best τ) i eqs
    dsimp [f] at h
    rw [← relabel_trans] at h
    change (bin (relabel π (relabel τ i))).val ≤ (bin (relabel π i)).val
    exact_mod_cast h
  · intro τ stab i hpre
    have eqs (j : Fin 6) : f j (τ.trans π) = f j π := by
      dsimp [f]
      rw [← relabel_trans]
      exact_mod_cast congrArg Fin.val (stab j)
    have h := dom_tail π (τ.trans π) 6 f (List.ofFn g) (best τ) eqs
    have hg : Dom π (τ.trans π) (List.ofFn g ++ []) := by simpa using h
    have eqg (j : Fin 6) (hj : j < i) : g j (τ.trans π) = g j π := by
      simp only [g, ← relabel_trans, hpre j hj]
    simpa only [g, ← relabel_trans, Function.comp_apply] using
      dom_index π (τ.trans π) 6 g [] hg i eqg

end OMA.Morley.Orbit
end

section
namespace OMA.Morley.Orbit
open Matrix OMA.S_arxiv_2609_06553 OMA.Morley.Dyadic

noncomputable def coordinates (K : FaceMatrix) (d : Fin 4 → ℝ) : Fin 6 → ℝ :=
  fun e => d (ends e).1 * K (ends e).1 (ends e).2 * d (ends e).2

theorem coordinates_relabel (K : FaceMatrix) (d : Fin 4 → ℝ) (hs : Kᵀ = K) (π : Perm) :
    coordinates (K.submatrix π π) (d ∘ π) = coordinates K d ∘ relabel π := by
  funext e
  have hn : π (ends e).1 ≠ π (ends e).2 :=
    fun h => (ne_of_lt (sorted_ends e)) (π.injective h)
  simp only [coordinates, Function.comp_apply, relabel, ends_edge _ _ hn, submatrix_apply]
  rcases le_total (π (ends e).1) (π (ends e).2) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h,
      Cover.transpose_entry hs (π (ends e).1) (π (ends e).2)]
    ring

theorem physical_relabel {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d)
    (π : Perm) : PhysicalData (K.submatrix π π) (S ∘ π) (d ∘ π) := by
  refine ⟨?_, fun i => p.diag (π i), ?_, p.psd.submatrix π, fun i => p.weights (π i),
    ?_, fun i => p.scales (π i), ?_⟩
  · ext i j
    exact Cover.transpose_entry p.symm (π i) (π j)
  · intro i j hij
    exact p.edges _ _ (fun h => hij (π.injective h))
  · change (normalGram K).submatrix π π *ᵥ (S ∘ π) = 0
    rw [submatrix_mulVec_equiv]
    have eqS : (S ∘ π) ∘ π.symm = S := by funext i; simp
    rw [eqS, p.kernel]
    rfl
  · have middle :
        ((4 : ℝ) • diagonal (fun i => d i^2) - vecMulVec d d).submatrix π π =
          (4 : ℝ) • diagonal (fun i => (d (π i))^2) - vecMulVec (d ∘ π) (d ∘ π) := by
      ext i j
      by_cases eq : i = j
      · subst j
        simp [submatrix_apply, vecMulVec_apply]
      · have ne : π i ≠ π j := fun h => eq (π.injective h)
        simp [submatrix_apply, vecMulVec_apply, eq, ne]
    change (normalGram K).submatrix π π =
      K.submatrix π π * ((4 : ℝ) • diagonal (fun i => (d (π i))^2) -
        vecMulVec (d ∘ π) (d ∘ π)) * K.submatrix π π
    rw [p.gram, ← middle, submatrix_mul_equiv, submatrix_mul_equiv]

def CellGoal (v : Fin 6 → Fin 8) : Prop :=
  ∀ (K : FaceMatrix) (S d : Fin 4 → ℝ), PhysicalData K S d →
    StableOrder v (coordinates K d) → (∀ e, Mem (binBox (v e)) (coordinates K d e)) →
    Cover.Cross K

theorem root_of_cells (cover : ∀ v, MaxBin v → CellGoal v) :
    type_of% @_root_.OMA.S_arxiv_2609_06553.main := by
  intro K hs hd he H hp _ hkernel hreg
  obtain ⟨S, hw, hk⟩ := hkernel
  obtain ⟨d, hpos, hg⟩ := hreg
  let p : PhysicalData K S d := ⟨hs, hd, he, hp, hw, hk, hpos, hg⟩
  have bounds (e : Fin 6) : 3/16 ≤ coordinates K d e ∧ coordinates K d e ≤ 1 := by
    have h := physical_edge_box p _ _ (ne_of_lt (sorted_ends e))
    exact ⟨h.1.le, h.2.le⟩
  obtain ⟨π, v, hmax, horder, hmem⟩ := canonical_bins (coordinates K d) bounds
  have hcoord := coordinates_relabel K d hs π
  obtain ⟨σ, ha, hb, hc⟩ := cover v hmax _ _ _ (physical_relabel p π)
    (hcoord.symm ▸ horder) (fun e => (congrFun hcoord e).symm ▸ hmem e)
  exact ⟨σ.trans π, ha, hb, hc⟩

end OMA.Morley.Orbit
end

section
namespace OMA.Morley.Orbit
open OMA.Morley.Dyadic

def permutations : List Perm := (List.finRange 4).flatMap fun a =>
  ([1,2,3] : List (Fin 4)).flatMap fun b => ([2,3] : List (Fin 4)).map fun c =>
    ((Equiv.swap 2 c).trans (Equiv.swap 1 b)).trans (Equiv.swap 0 a)

def prior (τ : Perm) (i : Fin 6) : Prop := ∀ j, j < i → relabel τ j = j

instance (τ : Perm) (i : Fin 6) : Decidable (prior τ i) :=
  inferInstanceAs (Decidable (∀ j : Fin 6, j < i → relabel τ j = j))

def licenses (v : Fin 6 → Fin 8) (i j : Fin 6) : Bool := permutations.any fun τ =>
  decide ((∀ n, v (relabel τ n) = v n) ∧ prior τ i ∧ relabel τ i = j)

def rules (v : Fin 6 → Fin 8) : List (Fin 6 × Fin 6) :=
  ((List.finRange 6).flatMap fun i => (List.finRange 6).map fun j => (i,j)).filter
    fun p => decide (p.1 < p.2) && licenses v p.1 p.2

theorem rule_le {v : Fin 6 → Fin 8} {y : Fin 6 → ℝ} (hy : StableOrder v y)
    {ij : Fin 6 × Fin 6} (hm : ij ∈ rules v) : y ij.2 ≤ y ij.1 := by
  have ht := (List.mem_filter.mp hm).2
  obtain ⟨_, he⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨τ, _, herr⟩ := List.any_eq_true.mp he
  obtain ⟨hfixed, hp, htarget⟩ := of_decide_eq_true herr
  simpa only [htarget] using hy τ hfixed ij.1 hp

def tightenPair (b : Fin 6 → I) (ij : Fin 6 × Fin 6) (e : Fin 6) : I :=
  if e = ij.1 then ⟨max (b ij.1).lo (b ij.2).lo, (b ij.1).hi⟩
  else if e = ij.2 then ⟨(b ij.2).lo, min (b ij.1).hi (b ij.2).hi⟩ else b e

theorem tightens {b : Fin 6 → I} {y : Fin 6 → ℝ} (h : BoxMem b y)
    (ij : Fin 6 × Fin 6) (hle : y ij.2 ≤ y ij.1) : BoxMem (tightenPair b ij) y := by
  intro e
  have order := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ U by norm_num [U])
  by_cases hi : e = ij.1
  · subst e
    rw [tightenPair, if_pos rfl]
    constructor
    · change ((max (b ij.1).lo (b ij.2).lo : ℤ) : ℝ) ≤ _
      rw [Int.cast_max]
      exact max_le (h ij.1).1 ((h ij.2).1.trans order)
    · exact (h ij.1).2
  · by_cases hj : e = ij.2
    · subst e
      rw [tightenPair, if_neg hi, if_pos rfl]
      constructor
      · exact (h ij.2).1
      · change _ ≤ ((min (b ij.1).hi (b ij.2).hi : ℤ) : ℝ)
        rw [Int.cast_min]
        exact le_min (order.trans (h ij.1).2) (h ij.2).2
    · rw [tightenPair, if_neg hi, if_neg hj]
      exact h e

def tightenAll (rs : List (Fin 6 × Fin 6)) (b : Fin 6 → I) : Fin 6 → I :=
  rs.foldl tightenPair b

theorem tighten_list {rs : List (Fin 6 × Fin 6)} {y : Fin 6 → ℝ}
    (hr : ∀ p ∈ rs, y p.2 ≤ y p.1) {b : Fin 6 → I} (hx : BoxMem b y) :
    BoxMem (tightenAll rs b) y := by
  induction rs generalizing b with
  | nil => exact hx
  | cons p ps ih =>
    exact ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))
      (tightens hx p (hr p (List.mem_cons_self ..)))

theorem tighten_canonical {v : Fin 6 → Fin 8} {y : Fin 6 → ℝ} (hy : StableOrder v y)
    {b : Fin 6 → I} (hb : BoxMem b y) : BoxMem (tightenAll (rules v) b) y :=
  tighten_list (fun _ hm => rule_le hy hm) hb

end OMA.Morley.Orbit
end

section
namespace OMA.Morley.Orbit
open OMA.Morley.Dyadic OMA.S_arxiv_2609_06553

abbrev Box := Fin 6 → I

def Bad (v : Fin 6 → Fin 8) (x : Box) : Prop :=
  ∃ (K : FaceMatrix) (S d : Fin 4 → ℝ), PhysicalData K S d ∧ ¬ Cover.Cross K ∧
    StableOrder v (coordinates K d) ∧ BoxMem x (coordinates K d)

theorem bad_tighten {v : Fin 6 → Fin 8} {x : Box} (h : Bad v x) :
    Bad v (tightenAll (rules v) x) := by
  obtain ⟨K,S,d,p,hbad,horder,hx⟩ := h
  exact ⟨K,S,d,p,hbad,horder,tighten_canonical horder hx⟩

theorem bad_split {v : Fin 6 → Fin 8} {x : Box} (h : Bad v x) (i : Fin 6) (cut : ℤ) :
    Bad v (Function.update x i (Dyadic.left (x i) cut)) ∨
    Bad v (Function.update x i (Dyadic.right (x i) cut)) := by
  obtain ⟨K,S,d,p,hbad,horder,hx⟩ := h
  exact (box_split hx i cut).imp (fun hl => ⟨K,S,d,p,hbad,horder,hl⟩)
    (fun hr => ⟨K,S,d,p,hbad,horder,hr⟩)

theorem no_bad_cell {v : Fin 6 → Fin 8} (closed : ¬ Bad v (fun e => binBox (v e))) :
    CellGoal v := by
  intro K S d p ord hx
  by_contra hn
  exact closed ⟨K,S,d,p,hn,ord,hx⟩

end OMA.Morley.Orbit
end
