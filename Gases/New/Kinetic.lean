module

public import Gases.New.ScatterResult
public import Gases.New.MaxwellDyadicCritical

@[expose] public section
/-! The two finite-ring results together with the longer windows and
the upper bound on their possible exponent. The same labelled shell,
dynamics and angle conditionings are used throughout. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory Scattering
open scoped ENNReal NNReal Topology
set_option maxHeartbeats 850000
variable {κ ε : ℝ}

def Fixed (hk : Small κ) (ε : ℝ) (μ : Measure Particle) : Prop :=
  IsProbabilityMeasure μ ∧ FirstMoment μ ∧
  Scattering.SmoothDensity (κ*ε) μ ∧ (∫ p, p.2 ∂μ) = 0 ∧ ε/3 ≤ (∫ p, cosine p.1 ∂μ) ∧
  (∀ c : ℝ, c < 1/8 → PhysicalPredictions hk (ballSet μ κ) (fun n => c * log (n:ℝ))) ∧
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    IsOpen {p : level κ n | p.val ∈ ballSet μ κ n} ∧
    (∀ ρ : Measure (Gas n), choiceLaw κ ρ →
      ENNReal.ofReal (exp (-5*n)) ≤ ρ (ballSet μ κ n) ∧
      ρ (ballSet μ κ n) ≤ ENNReal.ofReal (128*exp (-(n:ℝ)*ε^2/128))) ∧
    ∀ p ∈ ballSet μ κ n, ∀ t : ℝ, 0 ≤ t →
      wasserstein equilibrium (physical hk t p) ≤ Scattering.radius n * exp t + 137*ε/(1+t) ∧
      ‖Z (physical hk t p) 1‖ ≤ Scattering.radius n * exp t + ε * exp (-t)

def EquilibriumAndComponents (hk : Small κ) : Prop :=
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
      atTop (𝓝 0))

def Prepared (hk : Small κ) (ε : ℝ) (T : ℕ → ℝ) (err : ℕ → ℝ → ℝ) : Prop :=
  ∃ U : ∀ n : ℕ, Set (Gas n),
    (∀ᶠ n in atTop, ∀ [NeZero n], Long.Relaxation hk ε (T n) (err n) (U n)) ∧
    PhysicalPredictions hk (fun n => U n ∩ level κ n) T

theorem kinetic (hk : Small κ) (he : 0 < ε) (hh : ε ≤ 1/2) :
    EquilibriumAndComponents hk ∧ (∃ μ, Fixed hk ε μ) ∧
    (∃ U : ∀ n : ℕ, Set (Gas n),
      (∀ᶠ n in atTop, ∀ [NeZero n], PowerSelection hk ε (U n)) ∧
      PhysicalPredictions hk (fun n => U n ∩ level κ n) window) ∧
    (∀ α ∈ Ioo (0:ℝ) 1, Prepared hk ε (Long.extent α) (Dyadic.bound α)) ∧
    Prepared hk ε Dyadic.endpoint Dyadic.error ∧ IsLUB (Dyadic.exponents hk) 1 := by
  let h : Scattering.Data κ ε := ⟨hk,he,hh⟩
  refine ⟨equilibrium_prediction hk,?_,power_predictions hk he hh,
    fun _ ha => Dyadic.combined_predictions hk he hh ha.1 ha.2,
    Dyadic.near_predictions hk he hh,Dyadic.critical_power hk⟩
  refine ⟨h.initial,h.prob,h.moment,h.density,h.mean_zero,h.initial_cosine,
    fun _ hc => logarithmic_predictions h hc,?_⟩
  filter_upwards [h.probability] with n hn
  intro inst
  exact ⟨Scattering.relative h.moment κ,hn,fun _ hp _ ht => h.estimates hp ht⟩

end Gases.RingGas.Maxwell
