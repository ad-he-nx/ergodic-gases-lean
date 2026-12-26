module

public import PairSums.Jets
public import PairSums.Quartic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PairSums
open Real Set
open scoped ContDiff
set_option maxHeartbeats 600000
variable {a C : ℝ} {u v w : Plane}

namespace Profile
def Q (C s : ℝ) := exp (2*C+2)*(3 - 3*s + s^2)
def Q1 (C s : ℝ) := exp (2*C+2)*(-3 + 2*s)

lemma Qder (C s : ℝ) : HasDerivAt (Q C) (Q1 C s) s := by
  let d := hasDerivAt_id' s
  have H := (((d.const_mul 3).const_sub 3).add (d.fun_pow 2)).const_mul (exp (2*C+2))
  exact H.congr_deriv (by norm_num [Q1])

lemma Q1der (C s : ℝ) : HasDerivAt (Q1 C) (2*exp (2*C+2)) s := by
  have H := (((hasDerivAt_id' s).const_mul 2).const_add (-3)).const_mul (exp (2*C+2))
  exact H.congr_deriv (by ring)

lemma approx_first (C a : ℝ) (w : Plane) :
    D w (approx C a) = fun p => Q1 C (radius a p) * slope a w p := by
  have he : approx C a = fun p => Q C (radius a p) := by
    funext p
    simp only [approx,Q,radius,div_eq_mul_inv]
  rw [he]
  funext p
  exact ((radius_diff a p w).comp (Qder C _)).value

lemma approx_second (C a : ℝ) (v w : Plane) :
    D v (D w (approx C a)) = fun p =>
      2*exp (2*C+2)*slope a v p*slope a w p + Q1 C (radius a p)*slope a w v := by
  rw [approx_first]
  funext p
  exact (((radius_diff a p v).comp (Q1der C _)).mul (slope_diff a p v w)).value

end Profile

open Profile in
theorem taylor (ha : 0 < a) (C : ℝ) : Through 2 (approx C a) C a := by
  intro k hk p hp
  have h : Q1 C 1 = f1 C 1 := by rw [f1_at_one,Q1]; ring
  apply ContinuousMultilinearMap.ext
  intro m
  have cases' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases' with rfl|rfl|rfl
  · rw [iteratedFDeriv_zero_apply,iteratedFDeriv_zero_apply,approx,cap,hp,div_self ha.ne']
    norm_num
  · rw [iteratedFDeriv_one_apply,iteratedFDeriv_one_apply]
    change D (m 0) _ _ = D (m 0) _ _
    simp only [approx_first,cap_first ha,on_circle ha hp,h]
  · have eq : ![m 0,m 1] = m := by funext i; fin_cases i <;> rfl
    have H := second_eq (approx_smooth C a) p (m 0) (m 1)
    have G := second_eq (cap_smooth ha C) p (m 0) (m 1)
    rw [eq] at H G
    simp only [← H,← G,approx_second,cap_second ha,on_circle ha hp,h,f2_at_one]

end PairSums
