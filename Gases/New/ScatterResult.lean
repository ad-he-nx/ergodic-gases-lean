module

public import Gases.Models

public import Gases.New.ScatterProbability
public import Gases.New.ScatterCorrection
public import Gases.New.WindingLikelihood

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

open ProbabilityTheory

/- Smoothness is stated on the universal cover. The reference volume on
the cylinder is normalized angular measure times Lebesgue velocity measure. -/

theorem Data.density (h : Data κ ε) : SmoothDensity (κ*ε) h.initial :=
  smooth_push_bound (show |ε| < 1 by rw [abs_of_pos h.pos];linarith [h.half])
    h.U h.U_smooth h.U_lip h.U_periodic h.U_vel (h.profile 0) h.U_target

/-- The equilibrium prediction and one fixed non-equilibrium preparation,
including simultaneous bounds on every angle fibre. -/
theorem fixed_preparation (hk : Small κ) (he : 0 < ε) (hh : ε ≤ 1/2) :
    (∀ n : ℕ, ∀ [NeZero n], 2 ≤ n →
      IsProbabilityMeasure (shellLaw κ n) ∧
      (∀ᵐ p ∂shellLaw κ n, p ∈ level κ n) ∧
      Dynamics.Preserves (shellLaw κ n) (physical hk) ∧
      ¬ Dynamics.SetErgodic (shellLaw κ n) (physical hk) ∧
      ∀ ν : Measure (Gas n), (∀ᵐ p ∂ν, p ∈ level κ n) → Dynamics.SetErgodic ν (physical hk) →
        ∃ B : Set (Gas n), MeasurableSet B ∧ shellLaw κ n B = 0 ∧ ∀ᵐ p ∂ν, p ∈ B) ∧
    (∀ d : ℝ, 0 < d →
      Tendsto (fun n => shellLaw κ n {p | d ≤ wasserstein equilibrium p}) atTop (𝓝 0) ∧
      Tendsto (fun n => ⨆ γ : Angle, conditioned κ n γ {p | d ≤ wasserstein equilibrium p})
        atTop (𝓝 0)) ∧
    ∃ μ : Measure Particle, IsProbabilityMeasure μ ∧ FirstMoment μ ∧
      SmoothDensity (κ*ε) μ ∧ (∫ p, p.2 ∂μ) = 0 ∧ ε/3 ≤ (∫ p, cosine p.1 ∂μ) ∧
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
        IsOpen {p : level κ n | p.val ∈ ballSet μ κ n} ∧
        (∀ ρ : Measure (Gas n), choiceLaw κ ρ →
          ENNReal.ofReal (exp (-5*n)) ≤ ρ (ballSet μ κ n) ∧
          ρ (ballSet μ κ n) ≤ ENNReal.ofReal (128*exp (-(n:ℝ)*ε^2/128))) ∧
        ∀ p ∈ ballSet μ κ n, ∀ t : ℝ, 0 ≤ t →
          wasserstein equilibrium (physical hk t p) ≤ radius n * exp t + 137*ε/(1+t) ∧
          ‖Z (physical hk t p) 1‖ ≤ radius n * exp t + ε * exp (-t) := by
  let h : Data κ ε := ⟨hk,he,hh⟩
  refine ⟨(equilibrium_prediction hk).1,(equilibrium_prediction hk).2,
    h.initial,h.prob,h.moment,h.density,h.mean_zero,h.initial_cosine,?_⟩
  filter_upwards [h.probability] with n hn
  intro inst
  exact ⟨relative h.moment κ,hn,fun _ hp _ ht => h.estimates hp ht⟩
end Gases.RingGas.Scattering
