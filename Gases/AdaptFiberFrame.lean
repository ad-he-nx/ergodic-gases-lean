module

public import Gases.AdaptiveBase
public import Gases.FiberFrame

@[expose] public section
/-! A uniform bound on the contact functional and the area form. -/
noncomputable section
namespace Gases.Adaptive
open Surface Set Real Pole ODE Topology Metric Filter MeasureTheory
variable [Mask]
set_option linter.unusedSectionVars false

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}

lemma frame_functional_bound (g : Geo F Φ) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ x u, |contact F x u| ≤ K * ‖u‖) ∧
      ∀ x u v, |area F x u v| ≤ K * ‖u‖ * ‖v‖ := by
  obtain ⟨K,hk,h⟩ := frameSize_bounds g.smooth g.equivariant
  have hp : 0 ≤ K := zero_le_one.trans hk
  have comp (x u) : (J F x u)^2 + (R F x u)^2 ≤ K * ‖u‖^2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (h x u).2
  refine ⟨K,hk,fun x u => ?_,fun x u v => ?_⟩
  · have h₀ : (contact F x u)^2 ≤ K * ‖u‖^2 :=
      (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (h x u).2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs,mul_pow]
    exact h₀.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by decide : 2 ≠ 0)) (sq_nonneg _))
  · have sq : (area F x u v)^2 ≤
        ((J F x u)^2 + (R F x u)^2)*((J F x v)^2 + (R F x v)^2) := by
      unfold area
      nlinarith only [sq_nonneg (J F x u * J F x v + R F x u * R F x v)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs]
    exact (sq.trans (mul_le_mul (comp x u) (comp x v) (by positivity)
      (by positivity))).trans_eq (by ring)

end Gases.Adaptive
