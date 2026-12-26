module

public import Gases.New.ScatterField
public import Gases.New.MaxwellWaves

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

lemma bell_le (t : ℝ) : exp t * bell t ≤ 9/5 := by
  have hb : exp (1/4) ≤ 4/3 := by
    have h := add_one_le_exp (-(1/4))
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)] at h
    linarith
  have ha : exp (1/2) ≤ 9/5 := by
    rw [show (1:ℝ)/2 = 1/4+1/4 by ring,exp_add]
    nlinarith [exp_pos (1/4)]
  rw [bell,←exp_add]
  apply (exp_le_exp.mpr (show t + -t^2/2 ≤ 1/2 by nlinarith [sq_nonneg (t-1)])).trans
  exact ha

lemma wave_int [IsFiniteMeasure μ] (k θ : ℝ) :
    Integrable (fun p : Particle => wave k θ p.1) μ :=
  (integrable_const 1).mono' ((wave_meas _ _).comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

lemma free_field_formula (he : |ε| ≤ 1) (κ t : ℝ) (x : Angle) :
    field (freeLaw ε 0) κ (fun p => (shear t p).1) x =
      κ * (-(ε/2 * bell t * cos (π/2 - arg x))) := by
  haveI := freeLaw_prob he t
  have h (y : Particle) : kern κ (x - y.1) = κ *
      (2 * wave 2 (π/2-2*arg x) y.1 - wave 1 (π/2-arg x) y.1) := by
    rw [kern_diff,K]
    change _ = κ * (2 * cos (2*arg y.1 + _) - cos (1*arg y.1 + _))
    rw [show 2*arg y.1 + (π/2-2*arg x) = π/2-2*(arg x-arg y.1) by ring,
      show 1*arg y.1 + (π/2-arg x) = π/2-(arg x-arg y.1) by ring,
      cos_pi_div_two_sub,cos_pi_div_two_sub]
  have hc : Continuous (fun p : Particle => kern κ (x-p.1)) :=
    (kern_cont κ).comp (continuous_const.sub continuous_fst)
  unfold field
  rw [←integral_map (shear_cont t).measurable.aemeasurable hc.aestronglyMeasurable,
    ←freeLaw_shift]
  simp_rw [h]
  rw [integral_const_mul,integral_sub ((wave_int _ _).const_mul _) (wave_int _ _),
    integral_const_mul,freeLaw_harmonic he t _ _ (Or.inr rfl),
    freeLaw_harmonic he t _ _ (Or.inl rfl)]
  norm_num

lemma free_field_bound (he : 0 < ε) (he' : ε ≤ 1/2) (hk : Small κ) (t : ℝ) (x : Angle) :
    |exp t * field (freeLaw ε 0) κ (fun p => (shear t p).1) x| ≤ 9/10*κ*ε := by
  rw [free_field_formula (show |ε| ≤ 1 by rw [abs_of_pos he]; linarith),
    abs_mul,abs_of_pos (exp_pos _),abs_mul,abs_of_pos hk.1,abs_neg,abs_mul,
    abs_of_pos (show 0 < ε/2*bell t by unfold bell; positivity)]
  have hκ := hk.1
  have hb : 0 < bell t := exp_pos _
  calc
    _ ≤ exp t * (κ * (ε/2 * bell t * 1)) := by gcongr; exact abs_cos_le_one _
    _ = κ*ε/2 * (exp t * bell t) := by ring
    _ ≤ κ*ε/2 * (9/5) := by gcongr; exact bell_le _
    _ = _ := by ring
end Gases.RingGas.Scattering

