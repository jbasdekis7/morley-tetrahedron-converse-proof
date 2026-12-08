import MorleyTetrahedron.Leaves

/-! Start-cell keys, key lists, and bit-plane words for the orbit inventory. -/

section
namespace OMA.Morley.Geometry.Seeds

abbrev Header := Nat × Nat
def keys (h : Header) := (ids h.1 0 h.2).getD []
def relative : Nat → List Nat → Nat
  | _,[] => 0
  | base,a::as => if base ≤ a then (1 ||| relative a as) <<< (a-base) else 0

theorem relative_mem (as : List Nat) (base k : Nat) (hb : (relative base as).testBit k = true) :
    base+k ∈ as := by
  induction as generalizing base k with
  | nil => simp [relative] at hb
  | cons a as ih =>
    by_cases h : base ≤ a
    · simp only [relative,if_pos h,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_or,Bool.or_eq_true] at hb
      obtain ⟨ge,one | tail⟩ := hb
      · have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp one
        exact List.mem_cons.mpr (Or.inl (by omega))
      · have rest := ih a _ tail
        exact List.mem_cons.mpr (Or.inr (by rwa [show base+k = a+(k-(a-base)) by omega]))
    · simp [relative,h] at hb

def headerWord : List Header → Nat
  | [] => 0
  | h::hs => relative 0 (keys h) ||| headerWord hs

theorem header_mem (hs : List Header) (k : Nat) (hb : (headerWord hs).testBit k = true) :
    ∃ h ∈ hs, k ∈ keys h := by
  induction hs with
  | nil => simp [headerWord] at hb
  | cons h hs ih =>
    rw [headerWord,Nat.testBit_or,Bool.or_eq_true] at hb
    obtain here | there := hb
    · exact ⟨h,List.mem_cons_self,by simpa only [Nat.zero_add] using relative_mem (keys h) 0 k here⟩
    · obtain ⟨p,hp,hm⟩ := ih there
      exact ⟨p,List.mem_cons_of_mem _ hp,hm⟩

end OMA.Morley.Geometry.Seeds
end

section
namespace OMA.Morley.Geometry.Seeds

def ones (w : Nat) := (1 <<< w) - 1
def join (w lo hi : Nat) := (lo &&& ones w) ||| (hi <<< w)

def plane : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,p =>
    let w := 2^n
    if p = n then join w 0 (ones w)
    else let t := plane n p; join w t t

def stripe (s : Nat) := (ones 4096 / ((1 <<< (1 <<< s)) + 1)) <<< (1 <<< s)
def slotBit (i : Fin 6) (p : Fin 3) := 3*(5-i.val)+p.val
def digitPlane (page : Nat) (i : Fin 6) (p : Fin 3) : Nat :=
  let s := slotBit i p
  if s < 12 then stripe s else if page.testBit (s-12) then ones 4096 else 0

def step (a b t : Nat) :=
  let ne := a ^^^ b
  (ne &&& b) ||| ((ones 4096 ^^^ ne) &&& t)

def digit (page : Nat) (a b : Fin 6) (t : Nat) : Nat :=
  step (digitPlane page a 2) (digitPlane page b 2) (step (digitPlane page a 1) (digitPlane page b 1)
    (step (digitPlane page a 0) (digitPlane page b 0) t))

def lexWord (page : Nat) : (n : Nat) → (Fin n → Fin 6) → (Fin n → Fin 6) → Nat
  | 0,_,_ => ones 4096
  | n+1,a,b => digit page (a 0) (b 0) (lexWord page n (a ∘ Fin.succ) (b ∘ Fin.succ))

def readRow (r : List (Fin 6)) (i : Fin 6) : Fin 6 := r.getD i.val 0
def rowsWord (page : Nat) (rs : List (List (Fin 6))) : Nat :=
  rs.foldr (fun r t => lexWord page 6 (readRow r) id &&& t) (ones 4096)
def cachedRows : List (List (Fin 6)) :=
  [[0,1,2,3,4,5],[0,2,1,4,3,5],[1,0,2,3,5,4],[1,2,0,5,3,4],[2,1,0,5,4,3],[2,0,1,4,5,3],
   [0,3,4,1,2,5],[0,4,3,2,1,5],[3,0,4,1,5,2],[3,4,0,5,1,2],[4,3,0,5,2,1],[4,0,3,2,5,1],
   [3,1,5,0,4,2],[3,5,1,4,0,2],[1,3,5,0,2,4],[1,5,3,2,0,4],[5,1,3,2,4,0],[5,3,1,4,2,0],
   [4,5,2,3,0,1],[4,2,5,0,3,1],[5,4,2,3,1,0],[5,2,4,1,3,0],[2,5,4,1,0,3],[2,4,5,0,1,3]]

end OMA.Morley.Geometry.Seeds

namespace OMA.Morley.Geometry.Seeds
open OMA.Morley.Orbit

private theorem ones_at (w k : Nat) : (ones w).testBit k = decide (k < w) := by
  simp [ones,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

private theorem join_at (w lo hi k : Nat) :
    (join w lo hi).testBit k = if k < w then lo.testBit k else hi.testBit (k-w) := by
  simp only [join,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,ones_at]
  by_cases h : k < w
  · simp [h,Nat.not_le_of_lt h]
  · simp [h,Nat.le_of_not_gt h]

theorem plane_at (n p k : Nat) (hp : p < n) (hk : k < 2^n) : (plane n p).testBit k = k.testBit p := by
  induction n generalizing k p with
  | zero => omega
  | succ n ih =>
    have hk' : k < 2^n+2^n := by simpa [Nat.pow_succ,Nat.mul_two] using hk
    by_cases hl : k < 2^n
    · by_cases he : p = n
      · subst p
        simp [plane,join_at,hl,Nat.testBit_lt_two_pow hl]
      · have lt : p < n := by omega
        simp only [plane,if_neg he,join_at,if_pos hl,ih p k lt hl]
    · have hr : k - 2^n < 2^n := by omega
      have eq : k = 2^n+(k-2^n) := by omega
      by_cases he : p = n
      · subst p
        rw [plane,if_pos (rfl : n = n),join_at,if_neg hl,ones_at,decide_eq_true hr]
        conv_rhs => rw [eq,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hr]
        rfl
      · have lt : p < n := by omega
        simp only [plane,if_neg he,join_at,if_neg hl,ih p _ lt hr]
        conv_rhs => rw [eq,Nat.testBit_two_pow_add_gt lt]

theorem bin_lt (v : Fin 6 → Fin 8) : binId v < 262144 := by
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  have h2 := (v 2).isLt
  have h3 := (v 3).isLt
  have h4 := (v 4).isLt
  have h5 := (v 5).isLt
  unfold binId
  omega

private theorem stripes : ∀ s : Fin 12, stripe s = plane 12 s := by decide +kernel

theorem digit_at (v : Fin 6 → Fin 8) (i : Fin 6) (p : Fin 3) :
    (digitPlane (binId v/4096) i p).testBit (binId v%4096) = (v i).val.testBit p.val := by
  have hs : (v i).val = binId v / 2^(3*(5-i.val)) % 2^3 := by
    have f := seed_axis v i
    fin_cases i <;> first | exact (Nat.add_left_cancel f).symm | change (v 5).val = binId v / 1 % 8
    rw [Nat.div_one]
    exact (Nat.add_left_cancel f).symm
  have val : (binId v).testBit (slotBit i p) = (v i).val.testBit p.val := by
    rw [hs,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
    simp only [decide_eq_true p.isLt,Bool.true_and,slotBit,Nat.add_comm p.val]
  rw [← val]
  have hk : binId v % 4096 < 4096 := Nat.mod_lt _ (by decide)
  by_cases h : slotBit i p < 12
  · rw [digitPlane,if_pos h,stripes ⟨_,h⟩,plane_at _ _ _ h hk]
    exact (Nat.testBit_mod_two_pow (binId v) 12 _).trans (by simp [h])
  · have hi : (binId v / 2^12).testBit (slotBit i p-12) = (binId v).testBit (slotBit i p) := by
      rw [Nat.testBit_div_two_pow,Nat.sub_add_cancel (by omega)]
    rw [digitPlane,if_neg h]
    change (if (binId v / 2^12).testBit (slotBit i p-12) then ones 4096 else 0).testBit (binId v%4096) = _
    rw [hi]
    cases (binId v).testBit (slotBit i p) <;> simp [ones_at,hk]

private theorem step_at (a b t k : Nat) (hk : k < 4096) : (step a b t).testBit k =
    if a.testBit k = b.testBit k then t.testBit k else b.testBit k := by
  simp only [step,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,ones_at,decide_eq_true hk]
  cases a.testBit k <;> cases b.testBit k <;> cases t.testBit k <;> rfl

private theorem digit_decision : ∀ (a b : Fin 8) (t : Bool),
    (if a.val.testBit 2 = b.val.testBit 2 then
      (if a.val.testBit 1 = b.val.testBit 1 then
        (if a.val.testBit 0 = b.val.testBit 0 then t else b.val.testBit 0)
       else b.val.testBit 1) else b.val.testBit 2) =
    (if a = b then t else decide (a ≤ b)) := by decide +kernel

theorem digit_compare (v : Fin 6 → Fin 8) (a b : Fin 6) (t : Nat) :
    (digit (binId v/4096) a b t).testBit (binId v%4096) =
      if v a = v b then t.testBit (binId v%4096) else decide (v a ≤ v b) := by
  simp only [digit,step_at _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 4096)),digit_at]
  exact digit_decision _ _ _

theorem lex_at (v : Fin 6 → Fin 8) (n : Nat) (a b : Fin n → Fin 6) :
    (lexWord (binId v/4096) n a b).testBit (binId v%4096) = lexLE n (v ∘ a) (v ∘ b) := by
  induction n with
  | zero => exact (ones_at _ _).trans (decide_eq_true (Nat.mod_lt _ (by decide : 0 < 4096)))
  | succ n ih =>
    rw [lexWord,digit_compare,lexLE,ih]
    rfl

def permRow (p : Perm) := [relabel p 0,relabel p 1,relabel p 2,relabel p 3,relabel p 4,relabel p 5]

theorem cache_eq : permutations.map permRow = cachedRows := by decide +kernel

theorem orbit_at (v : Fin 6 → Fin 8) (h : MaxBin v) (ps : List Perm) :
    (rowsWord (binId v/4096) (ps.map permRow)).testBit (binId v%4096) = true := by
  induction ps with
  | nil => exact (ones_at _ _).trans (decide_eq_true (Nat.mod_lt _ (by decide : 0 < 4096)))
  | cons p ps ih =>
    change (lexWord (binId v/4096) 6 (readRow (permRow p)) id &&& rowsWord (binId v/4096) (ps.map permRow)).testBit (binId v%4096) = true
    have eq : readRow (permRow p) = relabel p := by funext i; fin_cases i <;> rfl
    rw [eq,Nat.testBit_and,ih,lex_at]
    exact Bool.and_true _ |>.trans (lexLE_of _ _ _ (h p))

end OMA.Morley.Geometry.Seeds
end
