import MorleyTetrahedron.Row

/-! Interval linear contractors with a fixed dyadic preconditioner. -/

section
namespace OMA.Morley.Linear
open OMA.Morley.Dyadic

abbrev Vec (α : Type) := Fin 6 → α
abbrev Mat (α : Type) := Fin 6 → Vec α
abbrev Box := Vec I

def Admits (base : Box) (j : Mat I) (v : Vec ℝ) : Prop :=
  ∃ (b : Vec ℝ) (M : Mat ℝ), BoxMem base b ∧ (∀ i, BoxMem (j i) (M i)) ∧
    ∀ i, b i + ∑ k, M i k * v k = 0

def Subbox (inner outer : Box) : Prop :=
  ∀ i, (outer i).lo ≤ (inner i).lo ∧ (inner i).hi ≤ (outer i).hi

def accum {n : ℕ} (a : I) (f : Fin n → I) : I :=
  Fin.foldl n (fun s i => add s (f i)) a

theorem mem_accum {n : ℕ} {a : I} {x : ℝ} {f : Fin n → I} {t : Fin n → ℝ}
    (ha : Mem a x) (ht : ∀ i, Mem (f i) (t i)) : Mem (accum a f) (x + ∑ i, t i) := by
  induction n with
  | zero => simpa [accum] using ha
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    unfold accum
    rw [Fin.foldl_succ_last]
    exact mem_add (ih (fun i => ht i.castSucc)) (ht _)

private theorem mem_zero : Mem (point 0) 0 := by simp [Mem, Raw, point]

def rawReject (base : Box) (j : Mat I) (d : Box) : Bool :=
  (List.finRange 6).any fun i =>
    disjoint (accum (base i) (fun k => mul (j i k) (d k))) (point 0)

theorem raw_sound {base d : Box} {j : Mat I} {v : Vec ℝ} (hd : BoxMem d v)
    (h : Admits base j v) : rawReject base j d = false := by
  obtain ⟨b, M, hb, hM, eqn⟩ := h
  apply List.any_eq_false.mpr
  intro i _
  have hz := mem_accum (hb i) (fun k => mem_mul (hM i k) (hd k))
  rw [eqn] at hz
  simp only [not_disjoint hz mem_zero, Bool.false_eq_true, not_false_eq_true]

def dot (w : Vec ℤ) (a : Box) : I :=
  accum (point 0) (fun k => mul (point (w k)) (a k))

private noncomputable def realDot (w : Vec ℤ) (b : Vec ℝ) : ℝ :=
  ∑ k, ((w k : ℝ) / U) * b k

private theorem mem_dot (w : Vec ℤ) {a : Box} {b : Vec ℝ} (ha : BoxMem a b) :
    Mem (dot w a) (realDot w b) := by
  simpa only [dot, realDot, zero_add] using
    mem_accum mem_zero (fun k => mem_mul (mem_point (w k)) (ha k))

private def cache {α : Type} (f : Vec α) : Vec α :=
  let a := Vector.ofFn f
  fun i => a[i.val]

private theorem cache_apply {α : Type} (f : Vec α) (i : Fin 6) : cache f i = f i := by
  simp [cache]

def leftBase (B : Mat ℤ) (base : Box) : Box := cache fun i => dot (B i) base

def leftMatrix (B : Mat ℤ) (j : Mat I) : Mat I :=
  cache fun i => cache fun l => dot (B i) (fun k => j k l)

theorem left_admits {base : Box} {j : Mat I} {v : Vec ℝ} (h : Admits base j v) (B : Mat ℤ) :
    Admits (leftBase B base) (leftMatrix B j) v := by
  obtain ⟨b, M, hb, hM, eqn⟩ := h
  refine ⟨fun i => realDot (B i) b, fun i l => realDot (B i) (fun k => M k l), ?_, ?_, ?_⟩
  · intro i
    simpa only [leftBase, cache_apply] using mem_dot (B i) hb
  · intro i l
    simpa only [leftMatrix, cache_apply] using mem_dot (B i) (fun k => hM k l)
  · intro i
    calc
      _ = ∑ k, ((B i k : ℝ) / U) * (b k + ∑ l, M k l * v l) := by
        simp only [realDot, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm (f := fun l k => ((B i k : ℝ) / U) * (M k l * v l))]
      _ = 0 := by simp [eqn]

def pivotOK (p : I) : Bool :=
  decide (U / 1024 ≤ (if p.hi < 0 then -p.hi else p.lo))

theorem pivot_sign {p : I} (h : pivotOK p = true) : 0 < p.lo ∨ p.hi < 0 := by
  by_cases hn : p.hi < 0
  · exact Or.inr hn
  · have hb : U / 1024 ≤ p.lo := by simpa only [pivotOK, if_neg hn, decide_eq_true_eq] using h
    exact Or.inl (lt_of_lt_of_le (by decide : 0 < U / 1024) hb)

theorem mem_pos {p : I} {x : ℝ} (hp : Mem p x) (h : 0 < p.lo) : 0 < x := by
  have hz := lt_of_lt_of_le (Int.cast_pos.mpr h : (0 : ℝ) < p.lo) hp.1
  exact pos_of_mul_pos_left hz (Int.cast_nonneg (by decide : 0 ≤ U))

theorem mem_neg_of_hi {p : I} {x : ℝ} (hp : Mem p x) (h : p.hi < 0) : x < 0 := by
  have hz := lt_of_le_of_lt hp.2 (Int.cast_lt_zero.mpr h : (p.hi : ℝ) < 0)
  exact neg_of_mul_neg_left hz (Int.cast_nonneg (by decide : 0 ≤ U))

theorem pivot_nonzero {p : I} {x : ℝ} (hp : Mem p x) (h : pivotOK p = true) : x ≠ 0 :=
  (pivot_sign h).elim (fun hv => ne_of_gt (mem_pos hp hv))
    (fun hv => ne_of_lt (mem_neg_of_hi hp hv))

def slot (h p d : I) : Option I :=
  if disjoint h (mul p d) then none
  else if pivotOK p then
    let q := inter d (divSigned h p)
    if q.hi < q.lo then none else some q
  else some d

theorem slot_sound {h p d : I} {a x : ℝ} (hh : Mem h (a*x)) (hp : Mem p a) (hd : Mem d x) :
    ∃ q, slot h p d = some q ∧ Mem q x := by
  rw [slot, not_disjoint hh (mem_mul hp hd)]
  by_cases hs : pivotOK p = true
  · have hq := mem_divSigned hh hp (pivot_sign hs)
    rw [mul_div_cancel_left₀ _ (pivot_nonzero hp hs)] at hq
    have hi := mem_inter hd hq
    have ho := Int.cast_le.mp (hi.1.trans hi.2)
    exact ⟨_, by simp [hs, not_lt_of_ge ho], hi⟩
  · exact ⟨_, by simp [hs], hd⟩

def rhs (g : Box) (m : Mat I) (d : Box) (i : Fin 6) : I :=
  neg (accum (g i) (fun k => if k = i then point 0 else mul (m i k) (d k)))

private theorem sum_without (i : Fin 6) (t : Vec ℝ) :
    (∑ k, if k = i then 0 else t k) + t i = ∑ k, t k := by
  have h : (∑ k, if k = i then t k else 0) = t i := by simp
  calc
    _ = ∑ k, ((if k = i then 0 else t k) + (if k = i then t k else 0)) := by
      rw [Finset.sum_add_distrib, h]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases he : k = i <;> simp [he]

private theorem mem_rhs {g d : Box} {m : Mat I} {b v : Vec ℝ} {M : Mat ℝ}
    (hd : BoxMem d v) (hb : BoxMem g b) (hM : ∀ i, BoxMem (m i) (M i))
    (eqn : ∀ i, b i + ∑ k, M i k * v k = 0) (i : Fin 6) :
    Mem (rhs g m d i) (M i i * v i) := by
  have he : -(b i + ∑ k, if k = i then 0 else M i k * v k) = M i i * v i := by
    linarith only [eqn i, sum_without i (fun k => M i k * v k)]
  rw [← he]
  apply mem_neg
  apply mem_accum (hb i)
  intro k
  by_cases h : k = i
  · simpa only [if_pos h] using mem_zero
  · simpa only [if_neg h] using mem_mul (hM i k) (hd k)

def entries (d : Vector I 6) : Box := fun i => d[i.val]

private theorem entries_ofFn (d : Box) : entries (Vector.ofFn d) = d := by
  funext i
  simp [entries]

def rowStep (g : Box) (m : Mat I) (d : Vector I 6) (i : Fin 6) : Option (Vector I 6) :=
  (slot (rhs g m (entries d) i) (m i i) (entries d i)).map (fun q => d.set i.val q)

theorem rowStep_sound {g : Box} {m : Mat I} {d : Vector I 6} {v : Vec ℝ}
    (hd : BoxMem (entries d) v) (h : Admits g m v) (i : Fin 6) :
    ∃ next, rowStep g m d i = some next ∧ BoxMem (entries next) v := by
  obtain ⟨b, M, hb, hM, eqn⟩ := h
  obtain ⟨q, hq, hmem⟩ := slot_sound (mem_rhs hd hb hM eqn i) (hM i i) (hd i)
  refine ⟨d.set i.val q, by simp [rowStep, hq], ?_⟩
  intro k
  by_cases he : i = k
  · subst k
    simpa only [entries, Vector.getElem_set_self] using hmem
  · have hk : i.val ≠ k.val := fun e => he (Fin.ext e)
    simpa only [entries, Vector.getElem_set_ne _ _ hk] using hd k

private theorem fold_invariant {α : Type} {n : ℕ} (P : α → Prop) (f : α → Fin n → α)
    (hf : ∀ x, P x → ∀ i, P (f x i)) {s : α} (hs : P s) : P (Fin.foldl n f s) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    exact hf _ (ih _ (fun x hx i => hf x hx i.castSucc)) _

def sweep (g : Box) (m : Mat I) (s : Option (Vector I 6)) : Option (Vector I 6) :=
  Fin.foldl 6 (fun r i => r.bind (fun d => rowStep g m d i)) s

def three (g : Box) (m : Mat I) (d : Box) : Option (Vector I 6) :=
  let run := sweep g m
  run (run (run (some (Vector.ofFn d))))

private theorem three_invariant (g : Box) (m : Mat I) (d : Box) (P : Option (Vector I 6) → Prop)
    (hi : P (some (Vector.ofFn d)))
    (hs : ∀ r, P r → ∀ i, P (r.bind (fun w => rowStep g m w i))) : P (three g m d) := by
  have hr (r) (h : P r) : P (sweep g m r) := fold_invariant P _ hs h
  exact hr _ (hr _ (hr _ hi))

theorem three_sound {g d : Box} {m : Mat I} {v : Vec ℝ}
    (hd : BoxMem d v) (h : Admits g m v) :
    ∃ q, three g m d = some q ∧ BoxMem (entries q) v := by
  apply three_invariant g m d (fun r => ∃ q, r = some q ∧ BoxMem (entries q) v)
  · exact ⟨_, rfl, by simpa only [entries_ofFn] using hd⟩
  · rintro _ ⟨q, rfl, hq⟩ i
    exact rowStep_sound hq h i

inductive Reason where
  | raw
  | seidel
  deriving DecidableEq

inductive Result where
  | drop (why : Reason)
  | keep (q : Box)

def Result.code : Result → ℕ
  | .drop .raw => 9
  | .drop .seidel => 10
  | .keep _ => 0

private def finish : Option (Vector I 6) → Result
  | none => .drop .seidel
  | some q => .keep (entries q)

private def applyPre (base : Box) (j : Mat I) (d : Box) : Option (Mat ℤ) → Result
  | none => .keep d
  | some w => finish (three (leftBase w base) (leftMatrix w j) d)

def contractWith (base : Box) (j : Mat I) (choose : Unit → Option (Mat ℤ)) (d : Box) : Result :=
  if rawReject base j d then .drop .raw
  else applyPre base j d (choose ())

def contract (base : Box) (j : Mat I) (B : Option (Mat ℤ)) (d : Box) : Result :=
  contractWith base j (fun _ => B) d

theorem contract_sound {base d : Box} {j : Mat I} {v : Vec ℝ}
    (hd : BoxMem d v) (h : Admits base j v) (B : Option (Mat ℤ)) :
    ∃ q, contract base j B d = .keep q ∧ BoxMem q v := by
  have e : contract base j B d = applyPre base j d B := by
    simp only [contract, contractWith, raw_sound hd h, Bool.false_eq_true, if_false]
  cases B with
  | none => exact ⟨d, e, hd⟩
  | some w =>
    obtain ⟨q, eqn, hq⟩ := three_sound hd (left_admits h w)
    exact ⟨entries q, e.trans (congrArg finish eqn), hq⟩

theorem Subbox.mem {q d : Box} {v : Vec ℝ} (s : Subbox q d) (hv : BoxMem q v) : BoxMem d v :=
  fun i => ⟨(Int.cast_le.mpr (s i).1).trans (hv i).1, (hv i).2.trans (Int.cast_le.mpr (s i).2)⟩

def centers (x : Box) : Vec ℤ := cache fun i => ((x i).lo + (x i).hi).tdiv 2

def offsets (x : Box) (c : Vec ℤ) : Box := cache fun i => sub (x i) (point (c i))

def restore (q : Box) (c : Vec ℤ) : Box := cache fun i => add (point (c i)) (q i)

noncomputable def delta (y : Vec ℝ) (c : Vec ℤ) : Vec ℝ := fun i => y i - (c i : ℝ) / U

private def translate (c : Vec ℤ) : Result → Result
  | .drop why => .drop why
  | .keep q => .keep (restore q c)

private abbrev AugRow := Vector ℤ 12
private abbrev Aug := Vector AugRow 6

private def mag (a : ℤ) : ℤ := max a (-a)

private def aLeft (r : AugRow) (i : Fin 6) : ℤ := r[i.val]'(by omega)
private def aRight (r : AugRow) (i : Fin 6) : ℤ := r[i.val+6]'(by omega)

private def scaleRow (r : AugRow) (denom : ℤ) : AugRow :=
  Vector.ofFn fun k => (r[k.val] * U).tdiv denom

private def augment (jc : Mat I) : Aug :=
  Vector.ofFn fun i =>
    let r : AugRow := Vector.ofFn fun k =>
      if hk : k.val < 6 then
        let a := jc i ⟨k.val, hk⟩
        (a.hi + a.lo).tdiv 2
      else if k.val = i.val+6 then U else 0
    let biggest := Fin.foldl 6 (fun t k => max t (mag (aLeft r k))) U
    scaleRow r biggest

private def pivotIndex (a : Aug) (i : Fin 6) : Fin 6 :=
  Fin.foldl 6 (fun best j =>
    if i < j ∧ mag (aLeft a[best.val] i) < mag (aLeft a[j.val] i) then j else best) i

private def eliminate (a : Aug) (i : Fin 6) : Option Aug :=
  let p := pivotIndex a i
  let row := a[p.val]
  let pivot := aLeft row i
  if pivot = 0 then none
  else
    let swapped := (a.set p.val a[i.val]).set i.val row
    Fin.foldlM 6 (fun t j =>
      let target := t[j.val]
      let coeff := aLeft target i
      if j = i ∨ coeff = 0 then some t
      else
        let r : AugRow := Vector.ofFn fun k => pivot * target[k.val] - coeff * row[k.val]
        let biggest := Fin.foldl 12 (fun z k => max z (mag r[k.val])) 0
        if biggest = 0 then none else some (t.set j.val (scaleRow r biggest))) swapped

def integerPrecondition (jc : Mat I) : Option (Mat ℤ) := do
  let a ← Fin.foldlM 6 eliminate (augment jc)
  let norms := cache fun i => Fin.foldl 6 (fun z k => z + mag (aRight a[i.val] k)) 0
  if (List.finRange 6).any (fun i => norms i == 0) then none
  else some (cache fun i => cache fun k => (aRight a[i.val] k * U).tdiv (norms i))

def contractInteger (base : Box) (jc j : Mat I) (x : Box) : Result :=
  let c := centers x
  translate c (contractWith base j (fun _ => integerPrecondition jc) (offsets x c))

end OMA.Morley.Linear
end
