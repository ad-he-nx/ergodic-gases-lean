module

public import Gases.New.ScatterSignal

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

namespace Data
variable (h : Data κ ε)

include h in
lemma small_bound : 2*(κ*ε) ≤ ε/50 := by
  linarith [mul_le_mul_of_nonneg_right h.small.2 h.pos.le]

lemma wave_distance (t θ : ℝ) :
    |(∫ p, wave 1 θ p.1 ∂h.law t) - ε/2*bell t*cos θ| ≤ 2*(κ*ε)*exp (-t) := by
  haveI := freeLaw_prob h.unit t
  have hu := h.test_bound t (wave_int 1 θ) (wave_int 1 θ) (wave_lip θ)
  simpa only [freeLaw_harmonic h.unit t _ _ (Or.inl rfl),if_true] using! hu

lemma initial_cosine : ε/3 ≤ ∫ p, cosine p.1 ∂h.initial := by
  have hh := (abs_le.mp (h.wave_distance 0 0)).1
  simp [bell] at hh
  have he (p : Particle) : cosine p.1 = wave 1 0 p.1 := by
    unfold wave
    rw [one_mul,add_zero]
    rfl
  simp_rw [he]
  change ε/3 ≤ ∫ p, wave 1 0 p.1 ∂h.law 0
  linarith [h.small_bound,h.pos]

lemma initial_wave : ε/3 ≤ ∫ p, wave 1 0 p.1 ∂h.initial := by
  have hh := (abs_le.mp (h.wave_distance 0 0)).1
  simp [bell] at hh
  change ε/3 ≤ ∫ p, wave 1 0 p.1 ∂h.law 0
  linarith [h.small_bound,h.pos]

lemma wave_decay (t θ : ℝ) : |∫ p, wave 1 θ p.1 ∂h.law t| ≤ ε*exp (-t) := by
  have hh := (abs_sub_abs_le_abs_sub _ _).trans (h.wave_distance t θ)
  have he : bell t ≤ 9/5*exp (-t) := by
    rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
    exact bell_le _
  have ep := h.pos
  have hp := mul_le_mul_of_nonneg_left he (show 0 ≤ ε/2 by positivity)
  have hc : |ε/2 * bell t * cos θ| ≤ ε/2 * bell t := by
    rw [abs_mul,abs_of_pos (show 0 < ε/2*bell t by unfold bell; positivity)]
    exact mul_le_of_le_one_right (by unfold bell; positivity) (abs_cos_le_one _)
  linarith [mul_le_mul_of_nonneg_right h.small_bound (exp_pos (-t)).le,
    mul_pos ep (exp_pos (-t))]

lemma expectation (ht : 0 ≤ t) (F : Probe) :
    |(∫ p, F.eval p ∂h.law t) - target F| ≤ 137*ε/(1+t) := by
  apply (abs_sub_le _ (∫ x, F.eval x ∂freeLaw ε t) _).trans
  apply (add_le_add (h.transfer t F) (freeLaw_mix h.pos h.half ht F)).trans
  have he : exp (-t) ≤ 1/(1+t) := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp t])
  have hl := (mul_le_mul_of_nonneg_right (show 2*(κ*ε) ≤ ε by
    linarith [h.small_bound,h.pos]) (exp_pos (-t)).le).trans (mul_le_mul_of_nonneg_left he h.pos.le)
  exact (add_le_add hl (le_refl _)).trans (le_of_eq (by ring))

end Data
end Gases.RingGas.Scattering

