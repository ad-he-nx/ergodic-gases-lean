module

public import Gases.ArcRegular
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
/-! Quadratic Taylor control implies a Lipschitz derivative on a smaller
closed interval. -/
noncomputable section
namespace Gases.Surface
open Set Real Metric Filter Topology
open scoped NNReal ContDiff ENat

variable {γ γ' : ℝ → State} {r R C : ℝ}

lemma derive_remainder (hR : 0 < R)
    (H : ∀ s t : ℝ, |s| ≤ r → |t| ≤ r → ‖γ s - γ t - (s-t) • γ' t‖ ≤ R * |s-t|^2)
    {t : ℝ} (ht : |t| < r) : HasDerivAt γ (γ' t) t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2,
    ball_mem_nhds t (div_pos hε hR)] with s hs hst
  rw [mem_ball,Real.dist_eq] at hst
  have E := (lt_div_iff₀ hR).mp hst
  refine (H s t (abs_lt.mpr hs).le ht.le).trans ?_
  rw [Real.norm_eq_abs,sq,← mul_assoc,mul_comm R]
  exact mul_le_mul_of_nonneg_right E.le (abs_nonneg _)

lemma derivative_lip
    (H : ∀ s t : ℝ, |s| ≤ r → |t| ≤ r → ‖γ s - γ t - (s-t) • γ' t‖ ≤ R * |s-t|^2)
    {s t : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ r) :
    ‖γ' s - γ' t‖ ≤ 2*R * |s-t| := by
  by_cases e : s=t
  · simp [e]
  have h := H t s ht hs
  rw [abs_sub_comm t s] at h
  have K := (norm_add_le _ _).trans (add_le_add (H s t hs ht) h)
  rw [show (γ s - γ t - (s-t) • γ' t) + (γ t - γ s - (t-s) • γ' s) =
      (s-t) • (γ' s - γ' t) by rw [smul_sub,← neg_sub s t,neg_smul]; abel,
      norm_smul,Real.norm_eq_abs] at K
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr (sub_ne_zero.mpr e))).mp
  linarith

theorem regular_of_remainder {ρ : ℝ} (hR : 0 < R)
    (H : ∀ s t : ℝ, |s| ≤ r → |t| ≤ r → ‖γ s - γ t - (s-t) • γ' t‖ ≤ R * |s-t|^2)
    (hρ : ρ < r) (hC : 2*R ≤ C) : ArcRegular ρ C γ γ' := by
  refine ⟨fun s hs => derive_remainder hR H (hs.trans_lt hρ),?_,?_⟩
  · intro s t hs ht
    exact (derivative_lip H (hs.trans hρ.le) (ht.trans hρ.le)).trans
      (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  · intro s t hs ht
    exact (H s t (hs.trans hρ.le) (ht.trans hρ.le)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem ArcRegular.smooth (h : ArcRegular r C γ γ') (hc : 0 < C) :
    ContDiffOn ℝ 1 γ (Ioo (-r) r) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs => (h.der s (abs_lt.mpr hs).le).differentiableAt.differentiableWithinAt,
    by simp,?_⟩
  rw [contDiffOn_zero]
  exact ((h.continuous hc).mono Ioo_subset_Icc_self).congr fun t ht =>
    (h.der t (abs_lt.mpr ht).le).deriv

end Gases.Surface
