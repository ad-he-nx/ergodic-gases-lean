module

public import Gases.New.ScatterField

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

variable {f : ℝ → ℝ} {a b c : ℝ}

lemma integral_growth (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hc : 0 ≤ c) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, f t - f a ≤ ∫ s in a..t, c * f s) :
    f b ≤ f a * exp (c * (b-a)) := by
  let G (t : ℝ) := f a + ∫ s in a..t, c * f s
  have H (t : ℝ) (ht : t ∈ Icc a b) : f t ≤ G t := (sub_le_iff_le_add'.mp (h t ht))
  have A (t : ℝ) : HasDerivAt G (c * f t) t := by
    have hu : Continuous (fun t => c*f t) := continuous_const.mul hf
    exact (intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable a t)
      hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt).const_add _
  have B : Continuous G := continuous_iff_continuousAt.mpr fun t => (A t).continuousAt
  have e : ‖G a‖ ≤ f a := by simp [G,abs_of_nonneg (hn a)]
  have l (t) (ht : t ∈ Ico a b) : ‖c*f t‖ ≤ c*‖G t‖ + 0 := by
    rw [add_zero,Real.norm_of_nonneg (mul_nonneg hc (hn _)),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((H t (Ico_subset_Icc_self ht)).trans (le_abs_self _)) hc
  have r := norm_le_gronwallBound_of_norm_deriv_right_le B.continuousOn
    (fun t _ => (A t).hasDerivWithinAt) e l b (right_mem_Icc.mpr hab)
  rw [gronwallBound_ε0,Real.norm_eq_abs] at r
  exact ((H b (right_mem_Icc.mpr hab)).trans (le_abs_self _)).trans r

lemma bidirectional (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hc : 0 ≤ c) (hab : a ≤ b)
    (h : ∀ s t, s ≤ t → |f t - f s| ≤ ∫ r in s..t, c * f r) :
    f b ≤ f a * exp (c * (b-a)) ∧ f a ≤ f b * exp (c * (b-a)) := by
  refine ⟨integral_growth hf hn hc hab fun t ht => (le_abs_self _).trans (h a t ht.1),?_⟩
  have H (t : ℝ) (ht : t ∈ Icc (-b) (-a)) :
      f (-t) - f (- -b) ≤ ∫ s in -b..t, c*f (-s) := by
    rw [intervalIntegral.integral_comp_neg (fun s => c*f s),neg_neg]
    apply (le_abs_self _).trans
    rw [abs_sub_comm]
    exact h (-t) b (by linarith [ht.1])
  have hd := integral_growth (hf.comp continuous_neg) (fun t => hn (-t)) hc
    (neg_le_neg hab) H
  simpa only [Function.comp_apply,neg_neg,neg_sub_neg] using! hd
end Gases.RingGas.Scattering

