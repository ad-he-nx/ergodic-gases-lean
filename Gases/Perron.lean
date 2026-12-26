module

public import Gases.PerronSum

@[expose] public section
/-! A stable orbit for each sufficiently small initial parameter. The fixed
point is obtained on a closed ball of radius proportional to the norm of
the parameter, so the initial displacement from the linear stable direction
is quadratic. -/
noncomputable section
namespace Gases.Perron
open Real Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction

lemma contraction_on_ball {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    {R : ℝ} (hR : 0 ≤ R) {f : V → V} (hm : ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ R)
    (hc : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f x-f y‖ ≤ (1/2:ℝ) * ‖x-y‖) :
    ∃ x, ‖x‖ ≤ R ∧ f x = x := by
  let S := closedBall (0 : V) R
  haveI : IsClosed S := isClosed_closedBall
  haveI : Nonempty S := ⟨⟨0,mem_closedBall_self hR⟩⟩
  have bound (x : S) : ‖x.1‖ ≤ R := by
    have H : x.1 ∈ closedBall (0 : V) R := x.2
    simpa only [mem_closedBall,dist_zero_right] using! H
  let g (x : S) : S := ⟨f x.1,by
    change f x.1 ∈ closedBall (0 : V) R
    rw [mem_closedBall,dist_zero_right]
    exact hm _ (bound x)⟩
  have h : ContractingWith (1/2 : ℝ≥0) g := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x.1) (f y.1) ≤ _ * dist x.1 y.1
    rw [dist_eq_norm,dist_eq_norm]
    simpa using! hc _ _ (bound x) (bound y)
  let x := ContractingWith.fixedPoint g h
  exact ⟨x.1,bound x,congrArg Subtype.val (show g x = x from h.fixedPoint_isFixedPt)⟩

namespace Bounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {η K L : ℝ} {F : ℕ → E → E} {A : ℕ → E →L[ℝ] E}
    {P Q : ℕ → ℕ → E →L[ℝ] E} (h : Bounds η K L F A P Q)
include h

lemma green_fixed (a : E) (ha : factor η K L * (2*K*‖a‖) ≤ 1/2) :
    ∃ w : ℕ →ᵇ E, ‖w‖ ≤ 2*K*‖a‖ ∧ h.green a w = w := by
  have hk := h.k
  have hf := h.factor_pos
  apply contraction_on_ball (by positivity)
  · intro w hw
    refine (h.green_bound a w).trans ?_
    have he := mul_le_mul
      ((mul_le_mul_of_nonneg_left hw hf.le).trans ha) hw (norm_nonneg w)
      (by norm_num : (0:ℝ) ≤ 1/2)
    nlinarith
  · intro w z hw hz
    refine (h.green_sub a w z).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (max_le hw hz) hf.le).trans ha) (norm_nonneg _)

theorem exists_orbit :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 < C ∧ ∀ a : E, ‖a‖ ≤ r → ∃ u : ℕ → E,
      (∀ n, u (n+1) = F n (u n)) ∧
      (∀ n, ‖u n‖ ≤ C * exp (-2*η*n) * ‖a‖) ∧
      ‖u 0 - P 0 0 a‖ ≤ C * ‖a‖^2 := by
  have hk := h.k
  have hf := h.factor_pos
  let C := max (2*K) (factor η K L * (2*K)^2)
  refine ⟨(1/2)/(factor η K L * (2*K)),by positivity,C,lt_max_of_lt_left (by positivity),?_⟩
  intro a ha
  have he := (le_div_iff₀ (by positivity : 0 < factor η K L * (2*K))).mp ha
  obtain ⟨w,hw,hg⟩ := h.green_fixed a (by linarith)
  refine ⟨orbit η w,h.green_motion hg,?_,?_⟩
  · intro n
    refine (orbit_norm η w n).trans ?_
    have hC : 2*K ≤ C := le_max_left _ _
    rw [mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))
      (decay_pos η n).le
  · rw [h.green_orbit hg,add_sub_cancel_left]
    have hC : factor η K L * (2*K)^2 ≤ C := le_max_right _ _
    have hb := h.corr_bound w 0
    rw [decay,Nat.cast_zero,mul_zero,exp_zero,one_mul] at hb
    refine hb.trans ?_
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hf.le
    rw [mul_pow,← mul_assoc] at H
    exact H.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

end Bounds
end Gases.Perron
