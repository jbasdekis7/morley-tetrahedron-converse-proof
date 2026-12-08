import MorleyTetrahedron.JointFrame

/-! Terminal tests of the branch-and-bound tree and their soundness. -/

section
namespace OMA.Morley.ForestLeaf
open OMA.Morley.Dyadic OMA.Morley.Orbit OMA.MorleySecant OMA.S_arxiv_2609_06553

inductive Reason (H : Type) where
  | empty
  | geometry
  | joint (hint : H)
  | contractor

abbrev JointCheck (H : Type) := Orbit.Box → H → Bool

variable {H : Type}

def SoundJoint (f : JointCheck H) : Prop :=
  ∀ {K : FaceMatrix} {S d : Fin 4 → ℝ} (_ : PhysicalData K S d) {x : Orbit.Box},
    BoxMem x (edge (scaled K d)) → ∀ t, f x t = false

def finish (check : JointCheck H) (pick : HullContract.Picker) (r : Reason H) (x : Orbit.Box) : Bool :=
  match r with
  | .empty => emptyBox x
  | .geometry => firstCheck x
  | .joint t => check x t
  | .contractor =>
    match HullContract.contract pick x with
    | .drop _ => true
    | .keep _ => false

theorem finish_sound {check : JointCheck H} (hc : SoundJoint check) (pick : HullContract.Picker)
    {v : Fin 6 → Fin 8} {x : Orbit.Box} (hb : Bad v x) (r : Reason H) :
    finish check pick r x = false := by
  cases r with
  | empty =>
    obtain ⟨_,_,_,_,_,_,hx⟩ := hb
    exact inhabited_box hx
  | geometry => exact false_of_impossible (fun h => firstCheck_sound h hb)
  | joint t =>
    obtain ⟨K,S,d,p,_,_,hx⟩ := hb
    exact hc p (fun e => scaled_coordinates K d e ▸ hx e) t
  | contractor =>
    obtain ⟨q,hq,_⟩ := HullContract.contract_bad hb pick
    simp only [finish,hq]

def rounds (check : JointCheck H) (pick : HullContract.Picker) (r : Reason H) : ℕ → Orbit.Box → Bool
  | 0,x => finish check pick r x
  | n+1,x =>
    match HullContract.contract pick x with
    | .drop _ => true
    | .keep q => rounds check pick r n q

theorem rounds_sound {check : JointCheck H} (hc : SoundJoint check) (pick : HullContract.Picker)
    (r : Reason H) {v : Fin 6 → Fin 8} (n : ℕ) {x : Orbit.Box} (hb : Bad v x) :
    rounds check pick r n x = false := by
  induction n generalizing x with
  | zero => exact finish_sound hc pick hb r
  | succ n ih =>
    obtain ⟨q,hq,hbq⟩ := HullContract.contract_bad hb pick
    simpa only [rounds,hq] using ih hbq

def checkLeaf (check : JointCheck H) (pick : HullContract.Picker) (v : Fin 6 → Fin 8)
    (n : ℕ) (r : Reason H) (x : Orbit.Box) : Bool :=
  rounds check pick r n (tightenAll (rules v) x)

theorem checkLeaf_sound {check : JointCheck H} (hc : SoundJoint check) (pick : HullContract.Picker)
    (v : Fin 6 → Fin 8) (n : ℕ) (r : Reason H) (x : Orbit.Box)
    (accepted : checkLeaf check pick v n r x = true) : ¬ Bad v x := by
  intro hb
  have h := rounds_sound hc pick r n (bad_tighten hb)
  rw [show rounds check pick r n (tightenAll (rules v) x) = true from accepted] at h
  contradiction

end OMA.Morley.ForestLeaf
end

section
namespace OMA.Morley.Geometry
open OMA.Morley.Dyadic

structure Six where
  ab : Nat
  ac : Nat
  ad : Nat
  bc : Nat
  bd : Nat
  cd : Nat
  deriving DecidableEq, BEq

def Six.get (a : Six) (i : Fin 6) : Nat :=
  match i.val with
  | 0 => a.ab | 1 => a.ac | 2 => a.ad | 3 => a.bc | 4 => a.bd | _ => a.cd

structure Cell where
  bin : Nat
  addr : Six
  deriving DecidableEq, BEq

def seed (k : Nat) : Cell :=
  ⟨k, ⟨8 + k / 32768 % 8, 8 + k / 4096 % 8, 8 + k / 512 % 8,
       8 + k / 64 % 8, 8 + k / 8 % 8, 8 + k % 8⟩⟩

end OMA.Morley.Geometry
end

section
namespace OMA.Morley.Geometry
open OMA.Morley.Dyadic OMA.Morley.Orbit OMA.S_arxiv_2609_06553

def binId (v : Fin 6 → Fin 8) : Nat :=
  (((((v 0).val*8+(v 1).val)*8+(v 2).val)*8+(v 3).val)*8+(v 4).val)*8+(v 5).val

theorem seed_axis (v : Fin 6 → Fin 8) (i : Fin 6) :
    (seed (binId v)).addr.get i = 8+(v i).val := by
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  have h2 := (v 2).isLt
  have h3 := (v 3).isLt
  have h4 := (v 4).isLt
  have h5 := (v 5).isLt
  fin_cases i <;> simp only [seed,binId,Six.get]
  · change _ = 8+(v 0).val
    omega
  · change _ = 8+(v 1).val
    omega
  · change _ = 8+(v 2).val
    omega
  · change _ = 8+(v 3).val
    omega
  · change _ = 8+(v 4).val
    omega
  · change _ = 8+(v 5).val
    omega

end OMA.Morley.Geometry
end

section
namespace OMA.Morley.Geometry

-- Each nibble contributes three payload bits and one continuation bit.
def gap : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | k+1, w =>
    if w < 16 then none else
    let d := w%16
    if d < 8 then some (d,w/16)
    else (gap k (w/16)).map fun (v,t) => (d%8+8*v,t)

def ids : Nat → Nat → Nat → Option (List Nat)
  | 0, _, w => if w = 1 then some [] else none
  | n+1, prev, w => do
    let (d,t) ← gap 6 w
    let id := prev+d
    if id ≥ 262144 then none else
      return id :: (← ids n id t)

end OMA.Morley.Geometry
end

section
namespace OMA.Morley.PacketLeaf
open OMA.Morley.Dyadic OMA.MorleySecant OMA.Morley.Orbit OMA.S_arxiv_2609_06553

def joint (x : Orbit.Box) (code : ℕ) : Bool :=
  match JointFrame.build x with
  | .error _ => true
  | .ok f => if code < 10625 then DualIndex.check f.P f.s code else false

theorem joint_sound : ForestLeaf.SoundJoint joint := by
  intro K S d phys x inside code
  obtain ⟨f,hf,hm⟩ := JointFrame.build_sound phys inside
  simp only [joint,hf]
  split
  · exact DualIndex.check_sound phys hm.matrix hm.squares _
  · rfl

def bins (id : ℕ) (e : Fin 6) : Fin 8 := Fin.ofNat 8 (((Geometry.seed id).addr.get e) - 8)

theorem bins_eq (v : Fin 6 → Fin 8) : bins (Geometry.binId v) = v := by
  funext i
  apply Fin.ext
  change (((Geometry.seed (Geometry.binId v)).addr.get i)-8)%8 = (v i).val
  rw [Geometry.seed_axis]
  simp [Nat.mod_eq_of_lt (v i).isLt]

def reason (op code : ℕ) : ForestLeaf.Reason ℕ :=
  if op%16 = 13 then .empty else
  if op%16 = 2 then .joint code else
  if op%16 = 9 ∨ op%16 = 10 then .contractor else .geometry

end OMA.Morley.PacketLeaf
end

section
namespace OMA.Morley.InitialGuards
open OMA.Morley.Dyadic OMA.Morley.Orbit OMA.S_arxiv_2609_06553

def hit (v : Fin 6 → Fin 8) (code : ℕ) : Bool :=
  Coarse.cellRejects v ||
  match JointFrame.cached v with
  | .error _ => true
  | .ok f => if code < 10625 then DualIndex.check f.P f.s code else false

theorem hit_sound {v : Fin 6 → Fin 8} {code : ℕ} (h : hit v code = true) : CellGoal v := by
  rcases Bool.or_eq_true_iff.mp h with hm | hj
  · exact Coarse.Mask.cell_goal hm
  · intro K S d p _ hb
    obtain ⟨f,hf,hen⟩ := JointFrame.cached_sound p v
      (fun e => scaled_coordinates K d e ▸ hb e)
    have no := DualIndex.check_sound p hen.matrix hen.squares code
    simp only [hf,no,ite_self,Bool.false_eq_true] at hj

end OMA.Morley.InitialGuards
end
