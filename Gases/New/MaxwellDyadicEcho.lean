module

public import Gases.New.MaxwellDyadicDrift

@[expose] public section
/-! The 0.48 lower bound on the joint position-velocity relaxation
rate, and its finite-particle counterpart on the logarithmic family. -/
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology
variable {n : ℕ} {κ ε t : ℝ}

lemma echo_free (he : |ε| ≤ 1) (ht : 0 ≤ t) :
    (∫ p, driftProbe 1 0 (-t) p ∂freeLaw ε t) = ε/2/(1+t) := by
  haveI := freeLaw_prob he 0
  haveI := freeLaw_prob he t
  have hr (p : Particle) : driftProbe 1 0 (-t) (shear t p) = wave 1 0 p.1/(1+t) := by
    simp [driftProbe,drift,shear,abs_of_nonneg ht]
  rw [freeLaw_shift,integral_map (shear_cont _).measurable.aemeasurable
    (by rw [←freeLaw_shift];exact driftProbe_integrable.aestronglyMeasurable)]
  simp_rw [hr]
  rw [integral_div,freeLaw_harmonic he 0 _ _ (Or.inl rfl)]
  simp [bell]

namespace Data
variable (h : Data κ ε)

theorem echo (ht : 0 ≤ t) :
    (12/25)*ε/(1+t) ≤ ∫ p, driftProbe 1 0 (-t) p ∂h.law t := by
  haveI := freeLaw_prob h.unit t
  have hu := h.test_bound t driftProbe_integrable driftProbe_integrable
    (driftProbe_lip (Or.inl rfl) 0 (-t))
  rw [echo_free h.unit ht] at hu
  have hb := mul_le_mul h.small_bound (exp_inv ht) (exp_pos _).le
    (by have := h.pos; positivity)
  have he : ε/2/(1+t) - ε/50*(1/(1+t)) = 12/25*ε/(1+t) := by ring
  linarith [(abs_le.mp hu).1]

theorem echo_particles [NeZero n] {p : Gas n}
    (hp : p ∈ ballSet h.initial κ n) (ht : 0 ≤ t) :
    12/25*ε/(1+t) - radius n*exp t ≤ wasserstein equilibrium (physical h.small t p) := by
  have hd := (h.forward p ht hp.2).le
  have hl := driftProbe_lip (Or.inl rfl) 0 (-t)
  have hu := (empirical_bound (h.law_moment t) (physical h.small t p)
    driftProbe_integrable hl).trans hd
  have he := empirical_bound equilibrium_moment (physical h.small t p)
    driftProbe_integrable hl
  rw [driftProbe_mean (Or.inl rfl),sub_zero] at he
  linarith [(abs_le.mp hu).1,(abs_le.mp he).2,h.echo ht]

end Data
end Gases.RingGas.Scattering
