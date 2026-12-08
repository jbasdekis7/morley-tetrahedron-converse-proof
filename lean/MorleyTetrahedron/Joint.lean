import MorleyTetrahedron.HullContract

/-! Joint kernel test over the four rows, indexed by a short hint. -/

section
namespace OMA.Morley.JointKernel
open Matrix OMA.S_arxiv_2609_06553 OMA.MorleySecant OMA.Morley.Dyadic

inductive Form where
  | difference (i k : Fin 4)
  | cubic (i : Fin 4)

structure Term where
  form : Form
  reverse : Bool
  weight : ℕ

noncomputable def value (K : FaceMatrix) (d : Fin 4 → ℝ) (f : Form) (j : Fin 4) : ℝ :=
  match f with
  | .difference i k => scaled K d i j - scaled K d k j
  | .cubic i => scaled K d i j * (K i j ^ 2 - 3)

theorem annihilates {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d) (f : Form) :
    ∑ j, value K d f j * (S j / d j) = 0 := by
  cases f with
  | difference i k =>
    have same (a : Fin 4) : ∑ j, (scaled K d a j - scaled K d 3 j) * (S j / d j) = 0 := by
      fin_cases a
      · exact (Basic.physical_kernel p).2 0
      · exact (Basic.physical_kernel p).2 1
      · exact (Basic.physical_kernel p).2 2
      · simp
    have hi := same i
    have hk := same k
    simp only [value, sub_mul, Finset.sum_sub_distrib] at hi hk ⊢
    linarith only [hi,hk]
  | cubic i =>
    have hz := congrFun p.kernel i
    change ∑ j, (3*K i j-K i j^3)/2 * S j = 0 at hz
    calc ∑ j, value K d (.cubic i) j * (S j / d j) =
        (-2*d i) * ∑ j, (3*K i j-K i j^3)/2 * S j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          simp only [value, scaled_apply]
          field_simp [(p.scales j).ne']
          ring
      _ = 0 := by rw [hz,mul_zero]

def qSquare (x a b : I) : I := inter (Basic.angleSquare x a b) ⟨U,4*U⟩

def range (P : Basic.IMatrix) (s : Basic.IScales) (f : Form) (j : Fin 4) : I :=
  match f with
  | .difference i k => sub (P i j) (P k j)
  | .cubic i => if i=j then scale (-2) (s i) else
      mul (P i j) (sub (qSquare (P i j) (s i) (s j)) (scalar 3))

theorem range_mem {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d)
    {P : Basic.IMatrix} {s : Basic.IScales} (hP : SecantBounds.Contains P (scaled K d))
    (hs : ∀ i, Mem (s i) (d i^2)) (f : Form) (j : Fin 4) : Mem (range P s f j) (value K d f j) := by
  cases f with
  | difference i k => exact mem_sub (hP i j) (hP k j)
  | cubic i =>
    by_cases eqn : i=j
    · subst j
      simpa only [range, if_true, value, scaled_diag p.diag, p.diag, one_pow,
        show (1:ℝ)-3 = -2 by norm_num, mul_comm (d i^2), Int.cast_neg, Int.cast_ofNat] using
        mem_scale (-2) (hs i)
    · have edge := p.edges i j eqn
      have angle := Basic.mem_angleSquare (di := d i) (dj := d j) (q := K i j)
        (scaled_apply K d i j ▸ hP i j) (hs i) (hs j) (p.scales i) (p.scales j) edge
      have bounds : Mem (⟨U,4*U⟩ : I) (K i j^2) := by
        obtain ⟨hl,hu⟩ := edge
        have l : 1 ≤ K i j^2 := by nlinarith only [hl, sq_nonneg (K i j-1)]
        have u : K i j^2 ≤ 4 := by
          nlinarith only [mul_self_lt_mul_self (show 0 ≤ K i j by linarith) hu]
        have pos : (0:ℝ) ≤ U := by norm_num [U]
        exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right l pos,
          by simpa using mul_le_mul_of_nonneg_right u pos⟩
      simpa only [range,if_neg eqn,value,qSquare,Int.cast_ofNat] using
        mem_mul (hP i j) (mem_sub (mem_inter angle bounds) (mem_scalar 3))

def lowerTick (P : Basic.IMatrix) (s : Basic.IScales) (t : Term) (j : Fin 4) : ℤ :=
  let a := range P s t.form j
  if t.reverse then -a.hi else a.lo

def score (P : Basic.IMatrix) (s : Basic.IScales) (T : Fin 4 → Term) (j : Fin 4) : ℤ :=
  ∑ i, ((T i).weight : ℤ) * lowerTick P s (T i) j

def certifies (P : Basic.IMatrix) (s : Basic.IScales) (T : Fin 4 → Term) : Bool :=
  decide ((∀ j, 0 ≤ score P s T j) ∧ ∃ j, 0 < score P s T j)

theorem lower_sum {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d)
    {P : Basic.IMatrix} {s : Basic.IScales} (hP : SecantBounds.Contains P (scaled K d))
    (hs : ∀ i, Mem (s i) (d i^2)) (t : Term) :
    ∑ j, (lowerTick P s t j : ℝ)*(S j/d j) ≤ 0 := by
  let c : ℝ := if t.reverse then -(U : ℝ) else (U : ℝ)
  have le (j : Fin 4) : (lowerTick P s t j : ℝ) ≤ value K d t.form j*c := by
    have mem := range_mem p hP hs t.form j
    cases h : t.reverse
    · simpa only [lowerTick, c, h, Bool.false_eq_true, if_false] using mem.1
    · simpa only [lowerTick, c, h, if_true, Int.cast_neg, mul_neg] using neg_le_neg mem.2
  calc ∑ j, (lowerTick P s t j : ℝ)*(S j/d j) ≤ ∑ j, (value K d t.form j*c)*(S j/d j) :=
         Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le j) (div_nonneg (p.weights j).le (p.scales j).le)
    _ = (∑ j, value K d t.form j*(S j/d j))*c := by
         rw [Finset.sum_mul]
         apply Finset.sum_congr rfl
         intro j _
         ring
    _ = 0 := by rw [annihilates p,zero_mul]

theorem excludes {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d)
    {P : Basic.IMatrix} {s : Basic.IScales} (hP : SecantBounds.Contains P (scaled K d))
    (hs : ∀ i, Mem (s i) (d i^2)) (T : Fin 4 → Term) : certifies P s T = false := by
  by_contra h
  have ht : certifies P s T = true := by simpa using h
  obtain ⟨non,⟨k,hk⟩⟩ := of_decide_eq_true ht
  have hz (j : Fin 4) := div_pos (p.weights j) (p.scales j)
  have pos : 0 < ∑ j, (score P s T j : ℝ)*(S j/d j) := by
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (by exact_mod_cast non j) (hz j).le
    · exact ⟨k, Finset.mem_univ _, mul_pos (by exact_mod_cast hk) (hz k)⟩
  have rearrange : ∑ j, (score P s T j : ℝ)*(S j/d j) =
      ∑ i, ((T i).weight : ℝ) * ∑ j, (lowerTick P s (T i) j : ℝ) * (S j/d j) := by
    simp only [score, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [rearrange] at pos
  exact not_lt_of_ge (Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (lower_sum p hP hs (T i))) pos

def term (id : Fin 20) (w : ℕ) : Term :=
  let n := id.val/2
  let form := if n < 6 then Form.difference (OMA.MorleySecant.left (Fin.ofNat 6 n))
                        (OMA.MorleySecant.right (Fin.ofNat 6 n))
              else Form.cubic (Fin.ofNat 4 (n-6))
  ⟨form,decide (id.val%2=1),w⟩

end OMA.Morley.JointKernel
end

section
namespace OMA.Morley.DualIndex
open OMA.Morley.Dyadic OMA.MorleySecant OMA.S_arxiv_2609_06553
open OMA.Morley.JointKernel

private def unrankAux (bound : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0,_,_,_ => []
  | fuel+1, x, k, j =>
    if k = 0 then [] else
    let n := (bound-x-1).choose (k-1)
    if j < n then x :: unrankAux bound fuel (x+1) (k-1) j
    else unrankAux bound fuel (x+1) k (j-n)

def indices (code : ℕ) : ℕ × List ℕ × List ℕ :=
  let (k,j) := if code < 80 then (1,code) else if code < 1220 then (2,code-80)
               else if code < 5780 then (3,code-1220) else (4,code-5780)
  let n := Nat.choose 4 k
  (k,unrankAux 20 20 0 k (j/n),unrankAux 4 4 0 k (j%n))

private def minor (k : ℕ) (v : Fin 4 → Fin 4 → ℤ) (i : Fin 4) : ℕ :=
  let b := fun (j : Fin 3) (r : Fin 3) => v j.succ (i.succAbove r) - v 0 (i.succAbove r)
  let det2 := fun a c u w : ℤ => a*w-c*u
  if k ≤ 1 then 1 else
  if k = 2 then |b 0 0|.toNat else
  if k = 3 then |det2 (b 0 0) (b 0 1) (b 1 0) (b 1 1)|.toNat else
    |b 0 0 * det2 (b 1 1) (b 1 2) (b 2 1) (b 2 2)
     - b 0 1 * det2 (b 1 0) (b 1 2) (b 2 0) (b 2 2)
     + b 0 2 * det2 (b 1 0) (b 1 1) (b 2 0) (b 2 1)|.toNat

def terms (P : Basic.IMatrix) (s : Basic.IScales) (code : ℕ) : Fin 4 → Term :=
  let (k,rs,cs) := indices code
  let row := Vector.ofFn fun i : Fin 4 => Fin.ofNat 20 (rs[i.val]?.getD 0)
  let col := Vector.ofFn fun i : Fin 4 => Fin.ofNat 4 (cs[i.val]?.getD 0)
  let a := Vector.ofFn fun j : Fin 4 => Vector.ofFn fun i : Fin 4 =>
    lowerTick P s (term row[i.val] 0) col[j.val]
  let T := Vector.ofFn fun i : Fin 4 =>
    term row[i.val] (if i.val < k then minor k (fun u v => a[u.val][v.val]) i else 0)
  fun i => T[i.val]

def check (P : Basic.IMatrix) (s : Basic.IScales) (code : ℕ) : Bool :=
  certifies P s (terms P s code)

theorem check_sound {K : FaceMatrix} {S d : Fin 4 → ℝ} (p : PhysicalData K S d)
    {P : Basic.IMatrix} {s : Basic.IScales} (hP : SecantBounds.Contains P (scaled K d))
    (hs : ∀ i, Mem (s i) (d i^2)) (code : ℕ) : check P s code = false :=
  excludes p hP hs _

end OMA.Morley.DualIndex
end
