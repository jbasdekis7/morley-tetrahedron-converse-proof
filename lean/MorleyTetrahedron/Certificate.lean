import MorleyTetrahedron.Keys

/-! The certificate interpreter: a tape of splits and terminal tests is replayed on a stack of
boxes; a completed replay proves that the start cells contain no counterexample. -/

section
namespace OMA.Morley.CompactLP
inductive Trie where
  | v (n : Nat)
  | b (l r : Trie)

def t0 : Trie := (.b (.v 2) (.b (.b (.v 128) (.b (.v 129) (.v 133))) (.b (.b (.v 258) (.b (.v 5) (.v 10))) (.b (.b (.v 130) (.v 131)) (.b (.v 132) (.b (.b (.v 18) (.b (.v 12) (.v 274))) (.b (.b (.b (.v 25) (.v 26)) (.b (.v 42) (.b (.v 9) (.v 21)))) (.b (.b (.b (.v 28) (.v 34)) (.b (.v 41) (.v 58))) (.b (.b (.v 290) (.b (.v 6) (.v 37))) (.b (.b (.v 44) (.v 50)) (.b (.v 57) (.v 306))))))))))))
def t1 : Trie := (.b (.b (.b (.v 10) (.v 130)) (.b (.v 133) (.b (.v 26) (.v 128)))) (.b (.b (.b (.v 129) (.v 131)) (.b (.v 132) (.v 258))) (.b (.b (.b (.v 9) (.v 12)) (.b (.v 25) (.v 28))) (.b (.b (.v 42) (.v 274)) (.b (.b (.v 2) (.b (.v 18) (.v 41))) (.b (.b (.v 58) (.b (.v 57) (.v 290))) (.b (.b (.b (.v 5) (.v 21)) (.b (.v 34) (.v 44))) (.b (.b (.v 306) (.b (.v 13) (.v 22))) (.b (.b (.v 60) (.b (.v 24) (.v 50))) (.b (.b (.v 76) (.b (.v 6) (.v 40))) (.b (.b (.v 56) (.v 71)) (.b (.b (.v 37) (.v 69)) (.b (.b (.v 38) (.v 72)) (.b (.b (.v 8) (.v 53)) (.b (.v 65) (.b (.v 54) (.v 67)))))))))))))))))
def t2 : Trie := (.b (.b (.v 10) (.b (.v 130) (.b (.v 26) (.v 128)))) (.b (.b (.b (.v 129) (.v 131)) (.b (.v 132) (.v 133))) (.b (.b (.b (.v 9) (.v 25)) (.b (.v 28) (.v 258))) (.b (.b (.v 274) (.b (.v 2) (.v 12))) (.b (.b (.v 42) (.b (.v 18) (.v 41))) (.b (.b (.v 58) (.b (.v 57) (.v 290))) (.b (.b (.b (.v 5) (.v 21)) (.b (.v 44) (.v 306))) (.b (.b (.b (.v 6) (.v 13)) (.b (.v 22) (.v 34))) (.b (.b (.v 60) (.b (.v 24) (.v 50))) (.b (.b (.v 76) (.b (.v 37) (.v 40))) (.b (.b (.v 56) (.v 72)) (.b (.b (.v 38) (.v 71)) (.b (.b (.v 53) (.v 67)) (.b (.v 69) (.b (.v 54) (.v 70))))))))))))))))
def t3 : Trie := (.b (.v 3700) (.b (.v 518) (.b (.b (.v 320) (.b (.v 16384) (.b (.v 530) (.v 3600)))) (.b (.b (.b (.b (.v 506) (.v 519)) (.b (.v 531) (.v 548))) (.b (.b (.v 698) (.v 830)) (.b (.v 2713) (.b (.v 332) (.v 722))))) (.b (.b (.b (.b (.v 860) (.v 1444)) (.b (.v 3701) (.v 10604))) (.b (.b (.b (.v 734) (.v 833)) (.b (.v 884) (.v 1124))) (.b (.b (.v 2256) (.v 2585)) (.b (.v 2592) (.v 2701))))) (.b (.b (.b (.b (.v 3602) (.v 4396)) (.b (.v 4972) (.v 5040))) (.b (.b (.v 5665) (.b (.v 134) (.v 584))) (.b (.b (.v 872) (.v 974)) (.b (.v 1112) (.v 2700))))) (.b (.b (.b (.b (.v 3280) (.v 3712)) (.b (.v 3796) (.v 4398))) (.b (.b (.v 9231) (.b (.v 321) (.v 532))) (.b (.b (.v 549) (.v 588)) (.b (.v 702) (.v 832))))) (.b (.b (.b (.b (.v 861) (.v 886)) (.b (.v 986) (.v 1101))) (.b (.b (.v 1178) (.v 1445)) (.b (.v 2702) (.v 3702)))) (.b (.b (.b (.v 3788) (.v 4497)) (.b (.v 4557) (.v 4792))) (.b (.b (.v 4948) (.v 4949)) (.b (.v 5372) (.v 9725))))))))))))

end OMA.Morley.CompactLP
end

section
namespace OMA.Morley.CompactLP
open OMA.Morley.Orbit

abbrev Move := Fin 6 × Bool
structure Work where
  key : Nat
  path : List Move
  deriving DecidableEq

def region (v : Fin 6 → Fin 8) : List Move → Orbit.Box
  | [] => fun e => binBox (v e)
  | (ax,side)::ps =>
    let b := region v ps
    let x := b ax
    let m := Dyadic.midpoint x
    Function.update b ax (if side then Dyadic.right x m else Dyadic.left x m)

def danger (t : Work) := Bad (PacketLeaf.bins t.key) (region (PacketLeaf.bins t.key) t.path)
def child (t : Work) (i : Fin 6) (s : Bool) : Work := ⟨t.key,(i,s)::t.path⟩

theorem children (t : Work) (i : Fin 6) (h : danger t) :
    danger (child t i false) ∨ danger (child t i true) :=
  bad_split h i (Dyadic.midpoint (region (PacketLeaf.bins t.key) t.path i))

def physical (t : Work) (op code : Nat) : Bool :=
  let v := PacketLeaf.bins t.key
  if t.path.isEmpty && op == 2 then InitialGuards.hit v code else
  ForestLeaf.checkLeaf PacketLeaf.joint HullContract.exact v (op/16)
    (PacketLeaf.reason op code) (region v t.path)

theorem physical_sound (t : Work) (op code : Nat) (h : physical t op code = true) : ¬ danger t := by
  unfold physical at h
  dsimp only at h
  split at h
  · rename_i hp
    have he : t.path = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hp).1
    rintro ⟨K,S,d,p,hn,ho,hm⟩
    rw [he] at hm
    exact hn (InitialGuards.hit_sound h K S d p ho hm)
  · exact ForestLeaf.checkLeaf_sound PacketLeaf.joint_sound HullContract.exact _ _ _ _ h

def Safe (ts : List Work) := ∀ t ∈ ts, ¬ danger t
theorem safe_cons (t : Work) (ts : List Work) : Safe (t::ts) ↔ ¬ danger t ∧ Safe ts := by
  simp [Safe]

def act (op code : Nat) (t : Work) (ts : List Work) : Option (List Work) :=
  if op < 128 then if physical t op code then some ts else none else
  if op < 134 then
    let ax := Fin.ofNat 6 (op-128)
    some (child t ax false :: child t ax true :: ts)
  else none

theorem act_sound (op code : Nat) (t : Work) (ts out : List Work)
    (h : act op code t ts = some out) (hs : Safe out) : Safe (t::ts) := by
  unfold act at h
  split at h
  · split at h
    · rename_i ok
      cases h
      exact (safe_cons _ _).mpr ⟨physical_sound _ _ _ ok,hs⟩
    · contradiction
  · split at h
    · cases h
      obtain ⟨hl,hr,ht⟩ := (safe_cons _ _).mp hs |>.imp_right (safe_cons _ _).mp
      exact (safe_cons _ _).mpr ⟨fun hb => (children _ _ hb).elim hl hr,ht⟩
    · contradiction

def readBits : Trie → Nat → Nat × Nat
  | .v n,w => (n,w)
  | .b l r,w => if w%2=0 then readBits l (w/2) else readBits r (w/2)

def pull (p : List Move) (w : Nat) : Nat × Nat × Nat :=
  let tab := match p with | [] => t0 | (_,s)::_ => if s then t2 else t1
  let (sym,rest) := readBits tab w
  if sym < 256 then (sym,10625,rest) else
  let (h,z) := readBits t3 rest
  if h=16384 then (sym-256,z%16384,z/16384) else (sym-256,h,z)

def run : Nat → Nat → List Work → Option (List Work)
  | 0,w,ts => if w=1 then some ts else none
  | n+1,w,ts => if w=1 then some ts else if w=0 then none else
    match ts with
    | [] => none
    | t::ss =>
      let (op,code,next) := pull t.path w
      (act op code t ss).bind (run n next)

theorem run_sound (fuel w : Nat) (ts out : List Work)
    (h : run fuel w ts = some out) (hs : Safe out) : Safe ts := by
  induction fuel generalizing w ts with
  | zero => simp only [run] at h; split at h <;> cases h; exact hs
  | succ n ih =>
    simp only [run] at h
    split at h
    · cases h; exact hs
    · split at h
      · contradiction
      · cases ts with
        | nil => contradiction
        | cons t ss =>
          rcases eq : pull t.path w with ⟨op,code,next⟩
          simp only [eq] at h
          cases ha : act op code t ss with
          | none => simp [ha] at h
          | some mid =>
            simp only [ha,Option.bind_some] at h
            exact act_sound _ _ _ _ _ ha (ih next mid h)

def digits : Nat → Nat → List Move
  | 0,_ => []
  | n+1,w => if w ≤ 1 then [] else
    (Fin.ofNat 6 (w%16/2),decide (w%2=1)) :: digits n (w/16)

def spine : List Move → List (List Move)
  | [] => [[]]
  | (ax,s)::p => ((ax,s)::p) :: ((if s then [] else [(ax,true)::p]) ++ (spine p).tail)

def state (ks : List Nat) (pos : Nat) : List Work :=
  let initial := fun (k : Nat) => Work.mk k []
  if pos=1 then ks.map initial else if pos=0 then [] else
  match ks.drop (pos%128) with
  | [] => []
  | k::rest => (spine (digits 64 (pos/128))).map (fun p => Work.mk k p) ++ rest.map initial

end OMA.Morley.CompactLP
end

section
namespace OMA.Morley.CompactLP
open OMA.Morley.Orbit OMA.Morley.Geometry.Seeds

def check (h : Header) (a b : Nat) (word : Nat) : Bool :=
  decide (run 256 word (state (keys h) a) = some (state (keys h) b))

structure Certified where
  head : Header
  complete : ∀ k ∈ keys head, CellGoal (PacketLeaf.bins k)

structure Chain (h : Header) where
  last : Nat
  pass : Safe (state (keys h) last) → Safe (state (keys h) 1)

def cStart (h : Header) : Chain h := ⟨1,id⟩

def cMore {h : Header} (p : Chain h) (b w : Nat)
    (ok : check h p.last b w = true := by decide +kernel) : Chain h :=
  ⟨b,fun hb => p.pass (run_sound _ _ _ _ (of_decide_eq_true ok) hb)⟩

def cEnd {h : Header} (p : Chain h) (w : Nat)
    (ok : check h p.last 0 w = true := by decide +kernel) : Certified := by
  refine ⟨h,fun k hk => no_bad_cell ?_⟩
  have hp := (cMore p 0 w ok).pass (by simp [cMore,state,Safe])
  exact hp (Work.mk k []) (by simp [state,hk])

theorem root (gs : List Certified)
    (cover : ∀ v, MaxBin v → ∃ h ∈ gs.map Certified.head, Geometry.binId v ∈ keys h) :
    type_of% @_root_.OMA.S_arxiv_2609_06553.main := by
  apply root_of_cells
  intro v hv
  obtain ⟨_,hh,hk⟩ := cover v hv
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hh
  simpa only [PacketLeaf.bins_eq] using g.complete _ hk

end OMA.Morley.CompactLP
end
