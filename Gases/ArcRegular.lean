module

public import Gases.PerronArcs

@[expose] public section
/-! Regularity conditions for local stable and unstable curves. -/
noncomputable section
namespace Gases.Surface

structure ArcRegular (r C : ℝ) (γ γ' : ℝ → State) : Prop where
  der : ∀ s, |s| ≤ r → HasDerivAt γ (γ' s) s
  lip : ∀ s t, |s| ≤ r → |t| ≤ r → ‖γ' s - γ' t‖ ≤ C * |s-t|
  rem : ∀ s t, |s| ≤ r → |t| ≤ r → ‖γ s - γ t - (s-t) • γ' t‖ ≤ C * |s-t|^2


open Set Metric
open scoped NNReal

theorem ArcRegular.continuous {r C : ℝ} {γ γ' : ℝ → State}
    (h : ArcRegular r C γ γ') (hc : 0 < C) : ContinuousOn γ' (Icc (-r) r) := by
  have H : LipschitzOnWith ⟨C,hc.le⟩ γ' (Icc (-r) r) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [dist_eq_norm,Real.dist_eq]
    exact h.lip s t (abs_le.mpr hs) (abs_le.mpr ht)
  exact H.continuousOn

end Gases.Surface
