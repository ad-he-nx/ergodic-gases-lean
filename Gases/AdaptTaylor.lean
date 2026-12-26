module

public import Gases.AdaptiveBase
public import Gases.FiberTaylor

@[expose] public section
noncomputable section
namespace Gases.Adaptive
open Set Real Pole ODE Topology MeasureTheory Filter Surface Metric
open scoped ENNReal NNReal ContDiff
variable [Mask] {N : ℕ} {F : ℝ → ℝ → ℝ} {e t σ η k ε B h : ℝ}
  {p v w x y : State} {Φ : ℝ → State → State}

theorem geodesic_unit_bounds (g : Geo F Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ 1 →
      (∀ p q, ‖Φ s p - Φ s q‖ ≤ C * ‖p-q‖) ∧
      (∀ p, ‖fderiv ℝ (Φ s) p‖ ≤ C) ∧
      ∀ p q, ‖fderiv ℝ (Φ s) p - fderiv ℝ (Φ s) q‖ ≤ C * ‖p-q‖ := by
  let f := vector F unitRate
  have d : Deck f := g.periods
  have h : ContDiff ℝ ∞ f := g.field_smooth
  obtain ⟨K,b⟩ := d.diff.bounded (h.continuous_fderiv (by simp))
  have h' := h.fderiv_right (m := ∞) (by simp)
  have dd : Deck (fderiv ℝ (fderiv ℝ f)) :=
    ⟨shift_df d.diff.x,shift_df d.diff.y,shift_df d.diff.dir⟩
  obtain ⟨L,bl⟩ := dd.bounded (h'.continuous_fderiv (by simp))
  have hf := h.differentiable (by simp)
  have hl := lipschitzWith_of_nnnorm_fderiv_le (C := L) (h'.differentiable (by simp)) bl
  have hk := lipschitzWith_of_nnnorm_fderiv_le (C := K) hf b
  let A := exp ((K:ℝ)+1)
  let C := max A (L*A^3)
  have hm : A ≤ C := le_max_left _ _
  refine ⟨C,(exp_pos _).trans_le hm,fun s hs => ⟨fun p q => ?_,fun p => ?_,fun p q => ?_⟩⟩
  · exact (g.flow.unit_lip hk hs p q).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  · exact (g.flow.unit_bound b hs p).trans hm
  · exact (g.flow.unit_jac_lip b hf hl hs p q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem geodesic_taylor (_d : General.Symmetric F) (g : Geo F Φ) :
    ∃ L : ℝ, 0 < L ∧ ∀ s : ℝ, |s| ≤ 1 →
      (∀ p q, ‖Φ s p - Φ s q‖ ≤ L * ‖p-q‖) ∧
      (∀ p, ‖fderiv ℝ (Φ s) p‖ ≤ L) ∧
      ∀ p v w, ‖(Φ s (p+v) - Φ s p - fderiv ℝ (Φ s) p v) -
        (Φ s (p+w) - Φ s p - fderiv ℝ (Φ s) p w)‖ ≤ L * max ‖v‖ ‖w‖ * ‖v-w‖ := by
  obtain ⟨L,hL,h⟩ := geodesic_unit_bounds g
  refine ⟨L,hL,fun s hs => ?_⟩
  obtain ⟨hl,hb,hj⟩ := h s hs
  exact ⟨hl,hb,taylor_lip hL.le (g.flow.diff s) hj⟩


end Gases.Adaptive
