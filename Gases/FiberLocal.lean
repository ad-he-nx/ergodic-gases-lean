module

public import Gases.FiberTaylor

@[expose] public section
/-! Uniform first-order control for small geodesic times. The linear
model for a short shift in time at p is (t,x) ↦ x + t • f p. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}

lemma local_jacobian (g : GeometricConclusions F Φ) (p : State) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → ∀ x ∈ closedBall p r,
      ‖fderiv ℝ (Φ t) x - ContinuousLinearMap.id ℝ State‖ ≤ ε := by
  obtain ⟨K,hK,hl⟩ := geodesic_unit_bounds g
  have H := (g.flow.tangent p 0).continuousAt
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp H (ε/2) (half_pos he)
  let r := min 1 (min (δ/2) (ε/2/K))
  refine ⟨r,by unfold r; positivity,fun t ht x hx => ?_⟩
  have ht' : |t| < δ := lt_of_le_of_lt (ht.trans
    ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hδ)
  have hc := hd (x := t) (by rwa [dist_zero_right,Real.norm_eq_abs])
  rw [dist_eq_norm,show Φ 0 = id from funext g.flow.start,fderiv_id] at hc
  have a : ‖x-p‖ ≤ ε/2/K := by
    rw [← dist_eq_norm]
    exact (mem_closedBall.mp hx).trans ((min_le_right _ _).trans (min_le_right _ _))
  have b := (hl t (ht.trans (min_le_left _ _))).2.2 x p
  have c := b.trans (show K * ‖x-p‖ ≤ ε/2 from by
    rw [mul_comm]; exact (le_div_iff₀ hK).mp a)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (Φ t) p) _).trans (by linarith)

lemma local_flow_slope (g : GeometricConclusions F Φ) (p : State) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ s t : ℝ, |s| ≤ r → |t| ≤ r → ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r,
      ‖Φ s x - Φ t y - (x-y) - (s-t) • vector F unitRate p‖ ≤ ε * (‖x-y‖ + |s-t|) := by
  obtain ⟨a,ha,hjac⟩ := local_jacobian g p he
  let f := vector F unitRate
  have H : ContinuousAt (fun z : ℝ × State => f (Φ z.1 z.2)) (0,p) :=
    (g.field_smooth.continuous.comp g.flow.joint).continuousAt
  obtain ⟨b,hb,hf⟩ := Metric.continuousAt_iff.mp H ε he
  let r := min a (b/2)
  have hr : r < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  refine ⟨r,by unfold r; positivity,fun s t hs ht x hx y hy => ?_⟩
  have h₁ : ‖Φ s x - Φ s y - (x-y)‖ ≤ ε * ‖x-y‖ := by
    have H := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => g.flow.diff s z)
      (fun z hz => hjac s (hs.trans (min_le_left _ _)) z
        (closedBall_subset_closedBall (min_le_left _ _) hz)) hy hx
    exact H
  let γ (u : ℝ) := Φ u y - u • f p
  let D (u : ℝ) := f (Φ u y) - f p
  have d (u) : HasDerivAt γ (D u) u := by
    simpa only [γ,D,f,one_smul] using! (g.flow.motion y u).sub
      ((hasDerivAt_id' u).smul_const (f p))
  have c (u) (hu : u ∈ Icc (-r) r) : ‖D u‖ ≤ ε := by
    have h : dist (u,y) (0,p) < b := by
      rw [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs]
      exact (max_le (abs_le.mpr hu) (mem_closedBall.mp hy)).trans_lt hr
    simpa only [D,g.flow.start,dist_eq_norm] using! (hf h).le
  have h₂ := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (d z).hasDerivWithinAt) c (abs_le.mp ht) (abs_le.mp hs)
  rw [Real.norm_eq_abs] at h₂
  rw [show Φ s x - Φ t y - (x-y) - (s-t) • vector F unitRate p =
      (Φ s x - Φ s y - (x-y)) + (γ s - γ t) from by
    unfold γ f
    rw [sub_smul]
    abel,mul_add]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end Gases.Surface
