module

public import Gases.Models

public import Gases.New.ScatterRadius
public import Gases.New.ScatterPrice
public import Gases.New.ScatterDecay
public import Gases.New.MaxwellWindow
public import Gases.New.MaxwellTransfer

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

variable [NeZero n] {ρ : Measure (Gas n)}

lemma choiceLaw.invariant (h : choiceLaw κ ρ) (hk : Small κ) (hn : 2 ≤ n) :
    Dynamics.Preserves ρ (physical hk) := by
  rcases h with rfl|⟨γ,rfl⟩
  · exact shell_invariant hk hn
  · exact conditioned_invariant hk hn γ

lemma choiceLaw.support (h : choiceLaw κ ρ) (hk : Small κ) (hn : 2 ≤ n) :
    ∀ᵐ p ∂ρ, p ∈ level κ n := by
  rcases h with rfl|⟨γ,rfl⟩
  · exact shell_support hk hn
  · exact (conditioned_support hk hn γ).mono fun _ h => h.1

omit [NeZero n] in
lemma open_test [IsProbabilityMeasure μ] (hi : FirstMoment μ) (r : ℝ) :
    IsOpen {p : Gas n | wasserstein μ p < r} :=
  isOpen_lt (wasserstein_cont hi) continuous_const

omit [NeZero n] in
lemma relative [IsProbabilityMeasure μ] (hi : FirstMoment μ) (κ : ℝ) :
    IsOpen {p : level κ n | p.val ∈ ballSet μ κ n} := by
  convert! (open_test (n:=n) hi (radius n)).preimage (continuous_subtype_val
    (p:=fun p => p ∈ level κ n)) using 1
  ext p
  exact and_iff_right p.property

namespace Data
variable (h : Data κ ε)

theorem estimates {p : Gas n} (hp : p ∈ ballSet h.initial κ n) (ht : 0 ≤ t) :
    wasserstein equilibrium (physical h.small t p) ≤ radius n * exp t + 137*ε/(1+t) ∧
    ‖Z (physical h.small t p) 1‖ ≤ radius n * exp t + ε * exp (-t) := by
  have hw := (h.forward p ht hp.2).le
  constructor
  · apply control_iff.mp
    intro F
    exact (abs_sub_le _ (∫ x, F.eval x ∂h.law t) _).trans (add_le_add
      ((general_wasserstein (h.law_moment t) _ F).trans hw) (h.expectation ht F))
  · let θ := -(Z (physical h.small t p) 1).arg
    have hu := (empirical_bound (h.law_moment t) (physical h.small t p)
      (wave_int 1 θ) (wave_lip θ)).trans hw
    rw [real_wave,show observable (physical h.small t p) 1 θ = _ from observable_max _ _] at hu
    linarith [(abs_le.mp hu).2,(abs_le.mp (h.wave_decay t θ)).2]

lemma initial_bias {p : Gas n} (hp : p ∈ ballSet h.initial κ n) (hn : radius n ≤ ε/12) :
    ε/4 ≤ (Z p 1).re := by
  have hu := (empirical_bound h.moment p (wave_int 1 0) (wave_lip 0)).trans hp.2.le
  rw [real_Z] at hu
  linarith [(abs_le.mp hu).1,h.initial_wave]

end Data
end Gases.RingGas.Scattering
