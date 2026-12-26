module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Discrete transport estimates for two pairs of tracking orbits.
An expanding transverse direction at one end suffices. No angle assumption
or derivative lower bound is required at the other end. -/
noncomputable section
namespace Gases.Holonomy
open Real Set Filter Topology Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Tracks (T : E → E) (δ ε : ℝ) (x y : E) :=
  ∀ n : ℕ, ‖T^[n] y - T^[n] x‖ ≤ δ * exp (-4*ε*n)

structure Control (B ε L : ℝ) (T : E → E) (x x' : E) (a : ℕ → ℝ) : Prop where
  diff : Differentiable ℝ T
  taylor : ∀ p v w, ‖(T (p+v) - T p - fderiv ℝ T p v) -
    (T (p+w) - T p - fderiv ℝ T p w)‖ ≤ L * max ‖v‖ ‖w‖ * ‖v-w‖
  pos : ∀ n, 0 < a n
  start : a 0 = 1
  scale : ∀ n j : ℕ, j ≤ n → a j ≤ B * exp (ε*j) * a n
  step : ∀ j, a j/B ≤ a (j+1)
  growth : ∀ n j : ℕ, j ≤ n →
    ‖fderiv ℝ (T^[n-j]) (T^[j] x)‖ ≤ B * exp (ε*j) * a n / a j
  transverse : ∀ n : ℕ, a n * ‖x'-x‖ / B ≤ ‖fderiv ℝ (T^[n]) x (x'-x)‖

variable {B ε L δ : ℝ} {T : E → E} {x x' y y' : E} {a : ℕ → ℝ}

def diffAt (T : E → E) (z z' : E) (j : ℕ) := T^[j] z' - T^[j] z

def lin (T : E → E) (x : E) (n j : ℕ) :=
  fderiv ℝ (T^[n-j]) (T^[j] x)

def defect (T : E → E) (x z z' : E) (j : ℕ) :=
  diffAt T z z' (j+1) - fderiv ℝ T (T^[j] x) (diffAt T z z' j)

def budget (B ε L δ : ℝ) :=
  18 * B^3 * exp ε * L * δ * (1-exp (-ε))⁻¹

def Near (T : E → E) (δ ε : ℝ) (x z z' : E) (n : ℕ) :=
  ∀ j < n, max ‖diffAt T x z' j‖ ‖diffAt T x z j‖ ≤ 9 * δ * exp (-2*ε*j)

omit [NormedSpace ℝ E] in
lemma diff_zero (T : E → E) (z z' : E) : diffAt T z z' 0 = z' - z := rfl

lemma lin_zero (T : E → E) (x : E) (n : ℕ) :
    lin T x n 0 = fderiv ℝ (T^[n]) x := by simp [lin]

lemma lin_end (T : E → E) (x : E) (n : ℕ) (v : E) :
    lin T x n n v = v := by
  simp only [lin,Nat.sub_self,iterate_zero,fderiv_id,ContinuousLinearMap.id_apply]

lemma lin_step (ht : Differentiable ℝ T) (x : E) {n j : ℕ} (hj : j < n) (v : E) :
    lin T x n j v = lin T x n (j+1) (fderiv ℝ T (T^[j] x) v) := by
  rw [lin,show n-j = n-(j+1)+1 by omega,iterate_succ,
    fderiv_comp _ ((ht.iterate _).differentiableAt) ht.differentiableAt,
    ContinuousLinearMap.comp_apply,lin,iterate_succ_apply']

lemma variation (ht : Differentiable ℝ T) (x z z' : E) (n : ℕ) :
    diffAt T z z' n - fderiv ℝ (T^[n]) x (z'-z) =
      ∑ j ∈ Finset.range n, lin T x n (j+1) (defect T x z z' j) := by
  let f (j : ℕ) := lin T x n j (diffAt T z z' j)
  calc
    _ = f n - f 0 := by
      unfold f
      rw [lin_end,lin_zero,diff_zero]
    _ = ∑ j ∈ Finset.range n, (f (j+1) - f j) := (Finset.sum_range_sub f _).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold f
      rw [lin_step ht x (Finset.mem_range.mp hj) (diffAt T z z' j),defect,map_sub]

namespace Control
variable (h : Control B ε L T x x' a)
include h

lemma defect_bound (z z' : E) (j : ℕ) :
    ‖defect T x z z' j‖ ≤ L * max ‖diffAt T x z' j‖ ‖diffAt T x z j‖ * ‖diffAt T z z' j‖ := by
  have H := h.taylor (T^[j] x) (diffAt T x z' j) (diffAt T x z j)
  simp only [diffAt,add_sub_cancel,sub_sub_sub_cancel_right] at H
  rw [sub_sub_sub_comm,sub_sub_sub_cancel_right,← map_sub,sub_sub_sub_cancel_right] at H
  simpa only [defect,diffAt,iterate_succ_apply'] using! H

lemma growth_initial (n : ℕ) (v : E) :
    ‖fderiv ℝ (T^[n]) x v‖ ≤ B * a n * ‖v‖ := by
  have H := h.growth n 0 (Nat.zero_le _)
  simp only [Nat.sub_zero,iterate_zero_apply,Nat.cast_zero,mul_zero,exp_zero,mul_one,
    h.start,div_one] at H
  exact ((fderiv ℝ (T^[n]) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right H (norm_nonneg _))

lemma growth_step (hb : 0 < B) {n j : ℕ} (hj : j < n) :
    ‖lin T x n (j+1)‖ ≤ B^2 * exp ε * exp (ε*j) * a n / a j := by
  refine (h.growth n (j+1) hj).trans ?_
  have hn := h.pos n
  have hp := h.pos j
  refine (div_le_div_of_nonneg_left (by positivity) (div_pos hp hb) (h.step j)).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add]
  field_simp

lemma term_bound (hb : 0 < B) (hl : 0 < L) (hd : 0 < δ)
    {z z' : E} {n j : ℕ} (hnear : Near T δ ε x z z' n) (hj : j < n)
    (hs : ‖diffAt T z z' j‖ ≤ 2*B*a j*‖z'-z‖) :
    ‖lin T x n (j+1) (defect T x z z' j)‖ ≤
      (18 * B^3 * exp ε * L * δ * a n * ‖z'-z‖) * exp (-ε)^j := by
  have hn := h.pos n
  have hp := h.pos j
  have H := (h.defect_bound z z' j).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hnear j hj) hl.le) hs (norm_nonneg _) (by positivity))
  refine ((lin T x n (j+1)).le_opNorm _).trans ?_
  refine (mul_le_mul (h.growth_step hb hj) H (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul,show (j:ℝ)* -ε = ε*j + (-2*ε*j) by ring,exp_add]
  field_simp
  ring

lemma error_bound (hb : 0 < B) (he : 0 < ε) (hl : 0 < L) (hd : 0 < δ)
    {z z' : E} {n : ℕ} (hnear : Near T δ ε x z z' n)
    (hs : ∀ j < n, ‖diffAt T z z' j‖ ≤ 2*B*a j*‖z'-z‖) :
    ‖diffAt T z z' n - fderiv ℝ (T^[n]) x (z'-z)‖ ≤
      budget B ε L δ * a n * ‖z'-z‖ := by
  rw [variation h.diff]
  refine (norm_sum_le _ _).trans ?_
  have H (j) (hj : j ∈ Finset.range n) :=
    h.term_bound hb hl hd hnear (Finset.mem_range.mp hj) (hs j (Finset.mem_range.mp hj))
  refine (Finset.sum_le_sum H).trans ?_
  rw [← Finset.mul_sum]
  have hr : exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have f := summable_geometric_of_lt_one (exp_pos _).le hr
  have g := f.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
  have hn := h.pos n
  refine (mul_le_mul_of_nonneg_left g (by positivity)).trans_eq ?_
  rw [tsum_geometric_of_lt_one (exp_pos _).le hr,budget]
  ring

end Control
end Gases.Holonomy
