module

public import Gases.New.MaxwellRiemann

@[expose] public section
/-! Free single-frequency dephasing against a Maxwellian. Translating by
half a spatial period changes the bell density by order one over time. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {f : ℝ → ℝ} {a : ℝ}

def likelihood (a x : ℝ) := exp (a*x - a^2/2)

lemma likelihood_formula (a : ℝ) (f : ℝ → ℝ) :
    (∫ x, likelihood a x * f x ∂normal) = ∫ x, f (x+a) ∂normal := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,integral_gaussianReal_eq_integral_smul
    one_ne_zero,← integral_add_right_eq_self (fun x => gaussianPDFReal 0 1 x •
      (likelihood a x * f x)) a]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [← gauss_eq,smul_eq_mul,← mul_assoc,gauss,bell,likelihood]
  rw [mul_assoc pref,← exp_add]
  ring_nf

lemma likelihood_i (a : ℝ) : Integrable (likelihood a) normal := by
  by_contra hn
  have H := likelihood_formula a (fun _ => 1)
  simp at H
  rw [integral_undef hn] at H
  exact zero_ne_one H

lemma i_bdd {g : ℝ → ℝ} (hc : Continuous g) {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    Integrable g normal :=
  (integrable_const B).mono' hc.aestronglyMeasurable (ae_of_all _ (by simpa using! hb))

private lemma shift_lower (hc : Continuous f) (hb : ∀ x, |f x| ≤ 4)
    (ha : 0 ≤ a) (ha' : a ≤ 4) :
    (∫ x, f x ∂normal) - (∫ x, f (x+a) ∂normal) ≤ 32*a := by
  have hi := i_bdd hc hb
  have hi' := i_bdd (hc.comp (continuous_id.add (continuous_const (y := a))))
    (g := fun x => f (x+a)) (fun x => hb _)
  have he (x : ℝ) : f x + 4 - 8*a*(x^2+3) ≤ likelihood a x * (f x + 4) := by
    have hu : 1 - a*(x^2+3) ≤ likelihood a x := by
      unfold likelihood
      apply le_trans _ (Real.add_one_le_exp _)
      nlinarith [mul_nonneg ha (sq_nonneg (x+1/2))]
    have h₀ : 0 ≤ f x + 4 := by linarith [(abs_le.mp (hb x)).1]
    have h₁ : f x + 4 ≤ 8 := by linarith [(abs_le.mp (hb x)).2]
    nlinarith [mul_le_mul_of_nonneg_right hu h₀,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a*(x^2+3) by positivity)]
  have it : Integrable (fun x => likelihood a x * (f x+4)) normal := by
    have hl : Continuous (likelihood a) := by unfold likelihood; fun_prop
    apply ((likelihood_i a).mul_const 8).mono' ((hl.mul (hc.add continuous_const)).aestronglyMeasurable)
    refine ae_of_all _ fun x => ?_
    rw [Pi.mul_apply,Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < likelihood _ _ from exp_pos _)]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_add_le (f x) 4,hb x,abs_of_pos (by norm_num : (0:ℝ) < 4)]) (exp_pos _).le
  have ih : Integrable (fun x => f x + 4) normal := hi.add (integrable_const _)
  have iq : Integrable (fun x : ℝ => x^2 + 3) normal := normal_sq_integrable.add (integrable_const _)
  have h := integral_mono (ih.sub (iq.const_mul (8*a))) it he
  simp only [Pi.sub_apply] at h
  rw [likelihood_formula a (fun x => f x+4),integral_sub ih (iq.const_mul _),
    integral_add hi (integrable_const _),integral_add hi' (integrable_const _),
    integral_const_mul,integral_add normal_sq_integrable (integrable_const _),normal_second] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith

lemma shift_cancel (hc : Continuous f) (hb : ∀ x, |f x| ≤ 4)
    (ha : 0 ≤ a) (ha' : a ≤ 4) (hx : ∀ x, |f x + f (x+a)| ≤ a) :
    |∫ x, f x ∂normal| ≤ 17*a := by
  have hi := i_bdd hc hb
  have hi' := i_bdd (hc.comp (continuous_id.add (continuous_const (y := a))))
    (g := fun x => f (x+a)) (fun x => hb _)
  have h := norm_integral_le_of_norm_le_const (μ := normal) (f := fun x => f x+f (x+a))
    (C := a) (ae_of_all _ (by simpa using! hx))
  rw [integral_add hi hi',Real.norm_eq_abs,probReal_univ,mul_one] at h
  have hm := shift_lower hc.neg (by simpa using! hb) ha ha'
  simp only [Pi.neg_apply, integral_neg] at hm
  have hp := shift_lower hc hb ha ha'
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

end Gases.RingGas.Maxwell
