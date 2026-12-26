module

public import PairSums.JetBase
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section
namespace PairSums
open scoped ContDiff
variable {u v w p q : Plane} {F G : Plane → ℝ} {a b C : ℝ}


namespace Profile

def t (s : ℝ) := (1+s)⁻¹
def f (C s : ℝ) := Real.exp (2*C + 4*t s)
def f1 (C s : ℝ) := -4*t s^2 * f C s
def f2 (C s : ℝ) := (8*t s^3 + 16*t s^4) * f C s
def f3 (C s : ℝ) := (-24*t s^4 - 96*t s^5 - 64*t s^6) * f C s

variable {s : ℝ}

lemma t_diff (hs : 0 ≤ s) : HasDerivAt t (-(t s)^2) s := by
  have H := ((hasDerivAt_id' s).const_add 1).inv (show 1+s ≠ 0 by positivity)
  exact H.congr_deriv (by simp [t,div_eq_mul_inv])

lemma f_diff (hs : 0 ≤ s) (C : ℝ) : HasDerivAt (f C) (f1 C s) s := by
  have H := (((t_diff hs).const_mul 4).const_add (2*C)).exp
  exact H.congr_deriv (by unfold f1 f;ring)

lemma f1_diff (hs : 0 ≤ s) (C : ℝ) : HasDerivAt (f1 C) (f2 C s) s := by
  have H := (((t_diff hs).fun_pow 2).const_mul (-4)).mul (f_diff hs C)
  exact H.congr_deriv (by unfold f2 f1;norm_num;ring)

lemma f2_diff (hs : 0 ≤ s) (C : ℝ) : HasDerivAt (f2 C) (f3 C s) s := by
  have x := ((t_diff hs).fun_pow 3).const_mul 8
  have y := ((t_diff hs).fun_pow 4).const_mul 16
  have H := (x.add y).mul (f_diff hs C)
  exact H.congr_deriv (by unfold f3 f1;norm_num;ring)

lemma f1_at_one (C : ℝ) : f1 C 1 = -Real.exp (2*C+2) := by
  norm_num [f1,f,t]

lemma f2_at_one (C : ℝ) : f2 C 1 = 2 * Real.exp (2*C+2) := by
  norm_num [f2,f,t]

lemma f3_at_one (C : ℝ) : f3 C 1 = (-11/2) * Real.exp (2*C+2) := by
  norm_num [f3,f,t]

end Profile

end PairSums

