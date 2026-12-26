module

public import Gases.PerronLinear
public import Gases.Hopf

@[expose] public section
/-! Quantitative local stable and unstable curves. The parameter is tangent
to a unit vector at the base point. Points on the curve approach each other
exponentially under continuous time and project to Hopf-related points on
every torus cover. -/
noncomputable section
namespace Gases.Surface
open ODE Real Set Metric Filter Topology
open scoped NNReal

structure StableArc (Φ : ℝ → State → State) (p v : State)
    (σ r c C : ℝ) (γ : ℝ → State) : Prop where
  radius : 0 < r
  rate : 0 < c
  constant : 0 < C
  base : γ 0 = p
  lower : ∀ s t, |s| ≤ r → |t| ≤ r → |s-t|/2 ≤ ‖γ s - γ t‖
  tangent : ∀ s t, |s| ≤ r → |t| ≤ r →
    ‖(γ s - γ t) - (s-t) • v‖ ≤ C * max |s| |t| * |s-t|
  tracking : ∀ s t, |s| ≤ r → |t| ≤ r → ∀ u : ℝ, 0 ≤ u →
    ‖Φ (σ*u) (γ s) - Φ (σ*u) (γ t)‖ ≤ C * exp (-(c*u)) * |s-t|

lemma circle_dist_le (T x y : ℝ) :
    dist (x : AddCircle T) (y : AddCircle T) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

lemma proj_dist_le (N : ℕ) (p q : State) :
    dist (proj N p) (proj N q) ≤ ‖p-q‖ := by
  rw [← dist_eq_norm]
  simp only [proj,Prod.dist_eq]
  exact max_le_max (max_le_max (circle_dist_le _ _ _) (circle_dist_le _ _ _))
    (circle_dist_le _ _ _)

namespace StableArc
variable {Φ : ℝ → State → State} {p v : State} {σ r c C : ℝ} {γ : ℝ → State}
    (h : StableArc Φ p v σ r c C γ)
include h

theorem strict_tangent : HasStrictDerivAt γ v 0 := by
  rw [hasStrictDerivAt_iff_hasStrictFDerivAt,hasStrictFDerivAt_iff_isLittleO,
    Asymptotics.isLittleO_iff]
  intro ε hε
  apply Metric.eventually_nhds_iff_ball.mpr
  refine ⟨min r (ε/C),lt_min h.radius (div_pos hε h.constant),?_⟩
  rintro ⟨s,t⟩ hst
  simp only [mem_ball,Prod.dist_eq,dist_zero_right,Real.norm_eq_abs] at hst
  have H := le_min_iff.mp hst.le
  have hm := max_le_iff.mp H.1
  have he := (le_div_iff₀ h.constant).mp H.2
  change ‖γ s - γ t - (s-t) • v‖ ≤ ε * ‖s-t‖
  rw [Real.norm_eq_abs]
  exact (h.tangent s t hm.1 hm.2).trans (mul_le_mul_of_nonneg_right
    (by rwa [mul_comm]) (abs_nonneg _))

theorem injective : InjOn γ (Icc (-r) r) := by
  intro s hs t ht he
  have H := h.lower s t (abs_le.mpr hs) (abs_le.mpr ht)
  rw [he,sub_self,norm_zero] at H
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))

theorem lipschitz {F : ℝ → ℝ → ℝ} (g : GeometricConclusions F Φ) :
    LipschitzOnWith ⟨C,h.constant.le⟩ γ (Icc (-r) r) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  have H := h.tracking s t (abs_le.mpr hs) (abs_le.mpr ht) 0 le_rfl
  simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_mk,mul_zero,neg_zero,exp_zero,mul_one,
    g.flow.start] using! H

theorem on_leaf {F : ℝ → ℝ → ℝ} (g : GeometricConclusions F Φ)
    (N : ℕ) {s t : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ r) :
    Hopf.leaf (descend N Φ) σ (proj N (γ s)) (proj N (γ t)) := by
  have hc : 0 < c/2 := half_pos h.rate
  refine ⟨0,c/2,hc,?_⟩
  filter_upwards [eventually_ge_atTop (C*|s-t|/(c/2)),eventually_ge_atTop (0:ℝ)] with u hu hu'
  rw [zero_add,proj_flow g.periods g.flow.toCompleteFlow,proj_flow g.periods g.flow.toCompleteFlow]
  refine (proj_dist_le N _ _).trans ((h.tracking s t hs ht u hu').trans ?_)
  have H : C * |s-t| ≤ exp (u*(c/2)) := by
    have H := (div_le_iff₀ hc).mp hu
    linarith [Real.add_one_le_exp (u*(c/2))]
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right H (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem base_leaf {F : ℝ → ℝ → ℝ} (g : GeometricConclusions F Φ)
    (N : ℕ) {t : ℝ} (ht : |t| ≤ r) :
    Hopf.leaf (descend N Φ) σ (proj N p) (proj N (γ t)) := by
  simpa only [h.base] using! h.on_leaf g N (s := 0) (by simpa using! h.radius.le) ht

end StableArc
end Gases.Surface
