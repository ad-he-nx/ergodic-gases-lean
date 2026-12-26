module

public import Gases.FiberGronwall
public import Gases.TorusCone

@[expose] public section
/-! A uniform Lipschitz bound for the nonlinear Taylor remainder of the
geodesic time maps, simultaneously for all |s| ≤ 1 and all base points.
The flow acts on the universal cover. Deck periodicity controls the
derivatives of the vector field globally. -/
noncomputable section
namespace Gases.ODE
open Set Filter Topology Metric Real
open scoped NNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma taylor_lip {f : E → E} {C : ℝ} (hc : 0 ≤ C) (hf : Differentiable ℝ f)
    (hl : ∀ p q, ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ C * ‖p-q‖) (p v w : E) :
    ‖(f (p+v) - f p - fderiv ℝ f p v) - (f (p+w) - f p - fderiv ℝ f p w)‖ ≤
      C * max ‖v‖ ‖w‖ * ‖v-w‖ := by
  let r := max ‖v‖ ‖w‖
  have B (z) (hz : z ∈ closedBall p r) : ‖fderiv ℝ f z - fderiv ℝ f p‖ ≤ C * r := by
    refine (hl z p).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rwa [←dist_eq_norm,←mem_closedBall]
  have hw : p+w ∈ closedBall p r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact le_max_right _ _
  have hv : p+v ∈ closedBall p r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact le_max_left _ _
  have h := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf z) B hw hv
  rw [add_sub_add_left_eq_sub,map_sub] at h
  rw [show (f (p+v) - f p - fderiv ℝ f p v) - (f (p+w) - f p - fderiv ℝ f p w) =
    f (p+v) - f (p+w) - (fderiv ℝ f p v - fderiv ℝ f p w) by abel]
  exact h

end Gases.ODE

namespace Gases.Surface
open ODE Real
open scoped NNReal ContDiff

variable {F P : ℝ → ℝ → ℝ} {e t : ℝ} {Φ : ℝ → State → State}

theorem geodesic_unit_bounds (g : GeometricConclusions F Φ) :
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

theorem geodesic_taylor (_d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ) :
    ∃ L : ℝ, 0 < L ∧ ∀ s : ℝ, |s| ≤ 1 →
      (∀ p q, ‖Φ s p - Φ s q‖ ≤ L * ‖p-q‖) ∧
      (∀ p, ‖fderiv ℝ (Φ s) p‖ ≤ L) ∧
      ∀ p v w, ‖(Φ s (p+v) - Φ s p - fderiv ℝ (Φ s) p v) -
        (Φ s (p+w) - Φ s p - fderiv ℝ (Φ s) p w)‖ ≤ L * max ‖v‖ ‖w‖ * ‖v-w‖ := by
  obtain ⟨L,hL,h⟩ := geodesic_unit_bounds g
  refine ⟨L,hL,fun s hs => ?_⟩
  obtain ⟨hl,hb,hj⟩ := h s hs
  exact ⟨hl,hb,taylor_lip hL.le (g.flow.diff s) hj⟩

end Gases.Surface
