import MorleyTetrahedron.BoxContract

/-! Row-hull contraction and the corner proposals used between rounds. -/

section
namespace OMA.Morley.RowHull
open OMA.Morley.Dyadic OMA.Morley.Linear

def AdmitsRow (base : I) (coeff : Box) (v : Vec ℝ) : Prop :=
  ∃ (b : ℝ) (m : Vec ℝ), Mem base b ∧ BoxMem coeff m ∧ b + ∑ k, m k * v k = 0

theorem ofAdmits {base : Box} {j : Mat I} {v : Vec ℝ} (h : Admits base j v) (i : Fin 6) :
    AdmitsRow (base i) (j i) v := by
  obtain ⟨b, m, hb, hm, he⟩ := h
  exact ⟨b i, m i, hb i, hm i, he i⟩

private def subtractTerms {n : ℕ} (a : I) (skip : Fin n → Bool) (term : Fin n → I) : I :=
  Fin.foldl n (fun s k => if skip k then s else sub s (term k)) a

private theorem mem_subtractTerms {n : ℕ} {a : I} {x : ℝ} {skip : Fin n → Bool}
    {term : Fin n → I} {t : Fin n → ℝ} (ha : Mem a x) (ht : ∀ k, Mem (term k) (t k)) :
    Mem (subtractTerms a skip term) (x - ∑ k, if skip k then 0 else t k) := by
  induction n with
  | zero => simpa [subtractTerms] using ha
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, sub_add_eq_sub_sub, subtractTerms, Fin.foldl_succ_last]
    have h := ih (skip := fun k => skip k.castSucc) (fun k => ht k.castSucc)
    unfold subtractTerms at h
    cases hk : skip (Fin.last n) with
    | true => simpa only [if_true, sub_zero] using h
    | false => simpa only [Bool.false_eq_true, if_false] using mem_sub h (ht (Fin.last n))

def residual (base : I) (coeff off : Box) (k : Fin 6) : I :=
  subtractTerms (neg base) (fun j => decide (j = k)) (fun j => mul (coeff j) (off j))

private theorem mem_residual {base : I} {coeff off : Box} {v m : Vec ℝ} {b : ℝ}
    (hb : Mem base b) (hm : BoxMem coeff m) (hv : BoxMem off v)
    (e : b + ∑ j, m j * v j = 0) (k : Fin 6) : Mem (residual base coeff off k) (m k * v k) := by
  have hsum : (∑ j, if j = k then 0 else m j * v j) + m k * v k = ∑ j, m j * v j := by
    have hk : (∑ j, if j = k then m j * v j else 0) = m k * v k := by simp
    rw [← hk, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = k <;> simp [h]
  have he : -b - (∑ j, if j = k then 0 else m j * v j) = m k * v k := by
    linarith only [hsum, e]
  simpa only [residual, decide_eq_true_eq, he] using
    mem_subtractTerms (skip := fun j => decide (j = k)) (mem_neg hb)
      (fun j => mem_mul (hm j) (hv j))

private abbrev threshold : ℤ := U / 1024
private abbrev small (p : I) := p.lo < threshold ∧ -threshold < p.hi

private def quotient (h p : I) : I :=
  if p.hi ≤ -threshold then ratioPositive (neg h) (neg p) else ratioPositive h p

private theorem mem_quotient {h p : I} {a x : ℝ} (hp : Mem p a) (hh : Mem h (a * x))
    (hs : ¬ small p) : Mem (quotient h p) x := by
  have ht : 0 < threshold := by decide
  by_cases hn : p.hi ≤ -threshold
  · have hneg : p.hi < 0 := by omega
    have hpos : 0 < (neg p).lo := by change 0 < -p.hi; omega
    have hz := (mem_neg_of_hi hp hneg).ne
    simpa [quotient, hn, mul_div_cancel_left₀ _ hz] using
      mem_ratioPositive (mem_neg hh) (mem_neg hp) hpos
  · have hpos : 0 < p.lo := by unfold small at hs; omega
    have hz := (mem_pos hp hpos).ne'
    simpa [quotient, hn, mul_div_cancel_left₀ _ hz] using mem_ratioPositive hh hp hpos

private def narrow (h p d : I) : Option I :=
  if disjoint h (mul p d) then none else
    let z := inter d (quotient h p)
    if z.hi < z.lo then none else some z

private theorem narrow_sound {h p d : I} {a x : ℝ} (hp : Mem p a) (hh : Mem h (a*x))
    (hd : Mem d x) (hs : ¬ small p) : ∃ q, narrow h p d = some q ∧ Mem q x := by
  have hi := mem_inter hd (mem_quotient hp hh hs)
  have ho := Int.cast_le.mp (hi.1.trans hi.2)
  exact ⟨_, by simp [narrow, not_disjoint hh (mem_mul hp hd), not_lt_of_ge ho], hi⟩

def pivot (base : I) (coeff : Box) (d : Vector I 6) (k : Fin 6) : Option (Vector I 6) :=
  let p := coeff k
  if small p then some d else
    (narrow (residual base coeff (entries d) k) p (entries d k)).map (fun q => d.set k.val q)

private theorem pivot_sound {base : I} {coeff : Box} {d : Vector I 6} {v : Vec ℝ}
    (hv : BoxMem (entries d) v) (ha : AdmitsRow base coeff v) (k : Fin 6) :
    ∃ next, pivot base coeff d k = some next ∧ BoxMem (entries next) v := by
  by_cases hs : small (coeff k)
  · exact ⟨d, by simp [pivot, hs], hv⟩
  obtain ⟨b, m, hb, hm, he⟩ := ha
  obtain ⟨q, e, hq⟩ := narrow_sound (hm k) (mem_residual hb hm hv he k) (hv k) hs
  refine ⟨d.set k.val q, by simp [pivot, hs, e], ?_⟩
  intro i
  by_cases hk : k = i
  · subst i
    simpa only [entries, Vector.getElem_set_self] using hq
  · have hki : k.val ≠ i.val := fun e => hk (Fin.ext e)
    simpa only [entries, Vector.getElem_set_ne _ _ hki] using hv i

private theorem fold_invariant {α : Type} {n : ℕ} (P : α → Prop) (f : α → Fin n → α)
    (hf : ∀ x, P x → ∀ i, P (f x i)) {s : α} (hs : P s) : P (Fin.foldl n f s) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    exact hf _ (ih _ (fun x hx i => hf x hx i.castSucc)) _

private def sweepRow (base : I) (coeff off : Box) : Option (Vector I 6) :=
  Fin.foldl 6 (fun r k => r.bind (fun d => pivot base coeff d k)) (some (Vector.ofFn off))

private theorem sweep_sound {base : I} {coeff off : Box} {v : Vec ℝ}
    (hv : BoxMem off v) (h : AdmitsRow base coeff v) :
    ∃ q, sweepRow base coeff off = some q ∧ BoxMem (entries q) v := by
  apply fold_invariant (fun r => ∃ q, r = some q ∧ BoxMem (entries q) v)
  · rintro _ ⟨q, rfl, hq⟩ k
    exact pivot_sound hq h k
  · exact ⟨_, rfl, fun i => by simpa only [entries, Vector.getElem_ofFn] using hv i⟩

private def shift (x : Box) (c : Vec ℤ) : Box := fun i => sub (x i) (point (c i))
private def unshift (d : Vector I 6) (c : Vec ℤ) : Box := fun i => add (entries d i) (point (c i))

def rowHull (base : I) (coeff : Box) (c : Vec ℤ) (x : Box) : Result :=
  match sweepRow base coeff (shift x c) with
  | none => .drop .seidel
  | some d => .keep (unshift d c)

theorem rowHull_sound {base : I} {coeff x : Box} {c : Vec ℤ} {y : Vec ℝ}
    (hx : BoxMem x y) (h : AdmitsRow base coeff (delta y c)) :
    ∃ q, rowHull base coeff c x = .keep q ∧ BoxMem q y := by
  have hv : BoxMem (shift x c) (delta y c) := fun i => mem_sub (hx i) (mem_point (c i))
  obtain ⟨q, he, hq⟩ := sweep_sound hv h
  refine ⟨unshift q c, by simp [rowHull, he], fun i => ?_⟩
  simpa only [unshift, delta, sub_add_cancel] using mem_add (hq i) (mem_point (c i))

end OMA.Morley.RowHull
end

section
namespace OMA.Morley.HullContract
open OMA.Morley.Dyadic OMA.Morley.Linear OMA.MorleySecant OMA.S_arxiv_2609_06553

abbrev Proposal := Fin 6 × Vec ℤ
abbrev Picker := Box → Vec ℤ → BoxContract.Prepared → List Proposal

def prepared (x : Box) (s xh : BoxContract.Heights) (c : Vec ℤ) : Option BoxContract.Prepared :=
  (BoxReplay.load x s xh c).map BoxReplay.view

theorem prepared_eq (x : Box) (s xh : BoxContract.Heights) (c : Vec ℤ) :
    prepared x s xh c = BoxContract.prepare x s xh c := BoxReplay.view_load x s xh c

private theorem val_ofFn {n : ℕ} {α : Type} (f : Fin n → α) :
    BoxReplay.val (Vector.ofFn f) = f := by funext i; simp [BoxReplay.val]

private theorem pack_eq {n m : ℕ} (f : Fin n → Fin m → I) : BoxReplay.entry (BoxReplay.pack f) = f := by
  funext i k
  simp [BoxReplay.entry, BoxReplay.pack, BoxReplay.val]

def centralJacobian (p : BoxContract.Prepared) : Mat I :=
  BoxReplay.entry (BoxReplay.proposal (BoxReplay.pack p.center) (Vector.ofFn p.heights))

structure Score where
  row : Fin 6
  num : ℤ
  den : ℤ

def score (x : Box) (b : SecantBounds.Bounds) (i : Fin 6) : Score :=
  let f := b.base i
  let span := Fin.foldl 6 (fun acc k =>
    let p := b.jac i k
    acc + max (-p.lo) p.hi * ((x k).hi - (x k).lo)) U
  ⟨i, if 0 < f.lo ∨ f.hi < 0 then |f.lo + f.hi| * U else 0, span⟩

private def ahead (a b : Score) : Bool :=
  let lhs := a.num*b.den
  let rhs := b.num*a.den
  decide (rhs < lhs ∨ rhs = lhs ∧ a.row ≤ b.row)

private def bestRows : ℕ → List Score → List (Fin 6)
  | 0, _ => []
  | n+1, scores =>
    match scores.foldl (fun best t => match best with
      | none => some t
      | some b => if ahead t b then some t else best) none with
    | none => []
    | some b => b.row :: bestRows n (scores.filter (fun t => t.row != b.row))

def rankedRows (x : Box) (b : SecantBounds.Bounds) : List (Fin 6) :=
  let scores := (List.finRange 6).map (score x b)
  let eligible := scores.filter fun t => decide (0 < t.den ∧ 11*t.den ≤ 100*t.num)
  bestRows 3 eligible

def corner (x : Box) (c : Vec ℤ) (b : SecantBounds.Bounds) (i : Fin 6) : Option Proposal :=
  let lower := 0 < (b.base i).lo
  let a := Vector.ofFn fun k =>
    let p := b.jac i k
    if 0 < p.lo then (if lower then (x k).lo else (x k).hi)
    else if p.hi < 0 then (if lower then (x k).hi else (x k).lo)
    else c k
  if (List.finRange 6).any (fun k => a[k.val] != c k) then some (i, fun k => a[k.val])
  else none

def exact : Picker := fun x c p => (rankedRows x p.bounds).filterMap (corner x c p.bounds)

private def offsetsAt (x : Box) (c : Vec ℤ) : Box := fun k => sub (x k) (point (c k))
private def absolute (d : Vector I 6) (c : Vec ℤ) : Box := fun k => add (entries d k) (point (c k))

private theorem offsets_mem {x : Box} {y : Vec ℝ} (hx : BoxMem x y) (c : Vec ℤ) :
    BoxMem (offsetsAt x c) (delta y c) := fun k => mem_sub (hx k) (mem_point (c k))

def rawOne (f : I) (m x : Box) (c : Vec ℤ) : Bool :=
  disjoint (accum f (fun k => mul (m k) (sub (x k) (point (c k))))) (point 0)

private theorem rawOne_sound {f : I} {m x : Box} {c : Vec ℤ} {y : Vec ℝ}
    (hx : BoxMem x y) (ha : RowHull.AdmitsRow f m (delta y c)) : rawOne f m x c = false := by
  obtain ⟨b, M, hb, hm, hz⟩ := ha
  have hh := mem_accum hb (fun k => mem_mul (hm k) (offsets_mem hx c k))
  rw [hz] at hh
  exact not_disjoint hh (by simp [Mem, Raw, point])

private def shifted (original : Box) (s xh : BoxContract.Heights) (a : Proposal) (x : Box) : Result :=
  match BoxReplay.load original s xh a.2 with
  | none => .keep x
  | some p =>
    let row := BoxReplay.selected p a.1
    let f := row.1
    let m := BoxReplay.val row.2
    if rawOne f m x a.2 then .drop .seidel else RowHull.rowHull f m a.2 x

private def readWeights (w : Vector (Vector ℤ 6) 6) (i k : Fin 6) : ℤ := w[i.val][k.val]

private def transformed (b : SecantBounds.Bounds) (B : Mat ℤ) (off : Box) :=
  let w := Vector.ofFn fun i => Vector.ofFn (B i)
  let g := Vector.ofFn (leftBase (readWeights w) b.base)
  let m := BoxReplay.pack (leftMatrix (readWeights w) b.jac)
  three (BoxReplay.val g) (BoxReplay.entry m) off

private theorem transformed_eq (b : SecantBounds.Bounds) (B : Mat ℤ) (off : Box) :
    transformed b B off = three (leftBase B b.base) (leftMatrix B b.jac) off := by
  have hw : readWeights (Vector.ofFn fun i => Vector.ofFn (B i)) = B := by
    funext i k
    simp [readWeights]
  simp only [transformed, hw, pack_eq, val_ofFn]

private def finish (p : BoxContract.Prepared) (c : Vec ℤ) (x : Box) : Result :=
  match integerPrecondition (centralJacobian p) with
  | none => .keep x
  | some B =>
    match transformed p.bounds B (offsetsAt x c) with
    | none => .drop .seidel
    | some d => .keep (absolute d c)

private def chain (r : Result) (next : Box → Result) : Result :=
  match r with
  | .drop why => .drop why
  | .keep q => next (BoxReplay.val (Vector.ofFn q))

private def walk {α : Type} (step : α → Box → Result) : List α → Box → Result
  | [], x => .keep x
  | i :: tail, x => chain (step i x) (walk step tail)

def withFrame (pick : Picker) (x : Box) (s xh : BoxContract.Heights) : Result :=
  let c := centers x
  match prepared x s xh c with
  | none => .keep x
  | some p =>
    if rawReject p.bounds.base p.bounds.jac (offsetsAt x c) then .drop .raw else
      let central := fun i => RowHull.rowHull (p.bounds.base i) (p.bounds.jac i) c
      chain (walk central (List.finRange 6) x) fun q =>
        chain (walk (shifted x s xh) (pick x c p) q) (finish p c)

def contract (pick : Picker) (x : Box) : Result :=
  match Frame.build x with
  | none => .keep x
  | some f => withFrame pick x f.s f.h

private def Preserves (y : Vec ℝ) (r : Result) : Prop := ∃ q, r = .keep q ∧ BoxMem q y

private theorem chain_sound {y : Vec ℝ} {r : Result} {f : Box → Result}
    (hr : Preserves y r) (hf : ∀ x, BoxMem x y → Preserves y (f x)) : Preserves y (chain r f) := by
  obtain ⟨q, rfl, hq⟩ := hr
  simpa only [chain, val_ofFn] using hf q hq

private theorem walk_sound {α : Type} {y : Vec ℝ} {step : α → Box → Result}
    (h : ∀ i x, BoxMem x y → Preserves y (step i x)) (is : List α) (x : Box) (hx : BoxMem x y) :
    Preserves y (walk step is x) := by
  induction is generalizing x with
  | nil => exact ⟨x, rfl, hx⟩
  | cons i tail ih => exact chain_sound (h i x hx) ih

private theorem shifted_sound {original : Box} {s xh : BoxContract.Heights} {P : FaceMatrix}
    (ph : BoxContract.Physical original s xh P) (a : Proposal) (x : Box) (hx : BoxMem x (edge P)) :
    Preserves (edge P) (shifted original s xh a x) := by
  unfold shifted
  cases hp : BoxReplay.load original s xh a.2 with
  | none => exact ⟨x, rfl, hx⟩
  | some p =>
    have he : BoxContract.prepare original s xh a.2 = some (BoxReplay.view p) := by
      simp only [← BoxReplay.view_load, hp, Option.map_some]
    have h := RowHull.ofAdmits (BoxContract.prepare_admits ph he) a.1
    simp only [BoxReplay.view, BoxReplay.bounds, val_ofFn] at h
    simp only [rawOne_sound hx h, Bool.false_eq_true, if_false]
    exact RowHull.rowHull_sound hx h

private theorem finish_sound {p : BoxContract.Prepared} {c : Vec ℤ} {y : Vec ℝ}
    (h : Admits p.bounds.base p.bounds.jac (delta y c)) (x : Box) (hx : BoxMem x y) :
    Preserves y (finish p c x) := by
  unfold finish
  simp only [transformed_eq]
  cases hb : integerPrecondition (centralJacobian p) with
  | none => exact ⟨x, rfl, hx⟩
  | some B =>
    obtain ⟨q, eqn, hq⟩ := three_sound (offsets_mem hx c) (left_admits h B)
    refine ⟨absolute q c, by simp only [eqn], fun i => ?_⟩
    simpa only [absolute, delta, sub_add_cancel] using mem_add (hq i) (mem_point (c i))

theorem withFrame_sound {x : Box} {s xh : BoxContract.Heights} {P : FaceMatrix}
    (ph : BoxContract.Physical x s xh P) (pick : Picker) :
    ∃ q, withFrame pick x s xh = .keep q ∧ BoxMem q (edge P) := by
  change Preserves (edge P) _
  unfold withFrame
  dsimp only
  cases hp : prepared x s xh (centers x) with
  | none => exact ⟨x, rfl, ph.edges⟩
  | some p =>
    have h := BoxContract.prepare_admits ph ((prepared_eq x s xh _).symm.trans hp)
    simp only [raw_sound (offsets_mem ph.edges _) h, Bool.false_eq_true, if_false]
    apply chain_sound
    · exact walk_sound (fun i _ hv => RowHull.rowHull_sound hv (RowHull.ofAdmits h i)) _ x ph.edges
    · intro v hv
      exact chain_sound (walk_sound (shifted_sound ph) _ v hv) (finish_sound h)

theorem contract_sound {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d) {x : Box}
    (hx : BoxMem x (edge (scaled K d))) (pick : Picker) :
    ∃ q, contract pick x = .keep q ∧ BoxMem q (edge (scaled K d)) := by
  obtain ⟨f, hf, hm⟩ := Frame.build_sound p hx
  simpa only [contract, hf] using withFrame_sound (BoxContract.of_frame p hx hm) pick

theorem contract_bad {v : Fin 6 → Fin 8} {x : Box} (hb : Orbit.Bad v x) (pick : Picker) :
    ∃ q, contract pick x = .keep q ∧ Orbit.Bad v q := by
  obtain ⟨K, S, d, p, hn, ho, hx⟩ := hb
  obtain ⟨q, he, hq⟩ := contract_sound p (fun k => Orbit.scaled_coordinates K d k ▸ hx k) pick
  exact ⟨q, he, K, S, d, p, hn, ho, fun k => (Orbit.scaled_coordinates K d k).symm ▸ hq k⟩

end OMA.Morley.HullContract
end
