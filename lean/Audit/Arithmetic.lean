import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! Scalar identities used in the frozen Morley covers.
The first endpoint is the prospective solution and the second is the dyadic center. -/

namespace MorleyCoverAudit.Arithmetic

def rowGram (s a b c : ℝ) :=
  4*(s^2+a^2+b^2+c^2)-(s+a+b+c)^2

def spread (a b c : ℝ) := (a-b)^2+(a-c)^2+(b-c)^2

def disc (a b c : ℝ) := 1+4*(a+b+c)-16*spread a b c

def branchSlope (s a b c : ℝ) := 1+2*(a+b+c)-6*s

def coord (s a b c : ℝ) := 3*a-s-b-c

theorem diagonal_discriminant (s a b c : ℝ) (hs : s = rowGram s a b c) :
    disc a b c = (branchSlope s a b c)^2 := by
  simp only [disc, spread, branchSlope, rowGram] at *
  linear_combination 12*hs

theorem discriminant_chord (a b c p q r u : ℝ) :
    disc (u*a+(1-u)*p) (u*b+(1-u)*q) (u*c+(1-u)*r) =
      u*disc a b c+(1-u)*disc p q r+16*u*(1-u)*spread (a-p) (b-q) (c-r) := by
  unfold disc spread
  ring

theorem centered_radicand (a b c p q r : ℝ) :
    disc a b c-disc p q r =
      (4-32*(2*p-q-r))*(a-p)+(4-32*(2*q-p-r))*(b-q)+(4-32*(2*r-p-q))*(c-r)-
      16*spread (a-p) (b-q) (c-r) := by
  unfold disc spread
  ring

theorem diagonal_secant (s a b c t p q r : ℝ)
    (hs : s = rowGram s a b c) (ht : t = rowGram t p q r) :
    (branchSlope s a b c+branchSlope t p q r)*(s-t) =
      2*((coord s a b c+coord t p q r)*(a-p)+(coord s b a c+coord t q p r)*(b-q)+
        (coord s c a b+coord t r p q)*(c-r)) := by
  simp only [branchSlope, coord, rowGram] at *
  linear_combination 2*hs - 2*ht

theorem residual_secant (x c p q n m : ℝ) :
    (x^3+p*(2*n-3*x))-(c^3+q*(2*m-3*c)) =
      (x-c)*(x^2+x*c+c^2-3*(p+q)/2)+(p-q)*(n+m-3*(x+c)/2)+(p+q)*(n-m) := by
  ring

end MorleyCoverAudit.Arithmetic
