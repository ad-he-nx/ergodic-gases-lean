module

public import Gases.New.RingTransfer
public import Gases.New.RadialLimit
public import Gases.New.RingWindow
public import Gases.New.RingResult

@[expose] public section
/-! Invariance, singularity of the ergodic components, and a growing
window of relaxation for the two spatial harmonics. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
open Dynamics
variable [NeZero n] {ε : ℝ}

theorem shell_invariant (hk : Small κ) (hn : 2 ≤ n) :
    Preserves (shellLaw κ n) (physical hk) :=
  invariant_of_limit hk (shell_limit hk hn)

theorem invariant_relaxation (hk : Small κ) (hn : 4096 ≤ n)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    IsProbabilityMeasure (shellLaw κ n) ∧
    (∀ᵐ p ∂shellLaw κ n, p ∈ level κ n) ∧
    Preserves (shellLaw κ n) (physical hk) ∧
    (shellLaw κ n).map J = AddCircle.haarAddCircle ∧
    ¬SetErgodic (shellLaw κ n) (physical hk) ∧
    (∀ ν : Measure (Gas n), (∀ᵐ p ∂ν, p ∈ level κ n) → SetErgodic ν (physical hk) →
      ∃ B : Set (Gas n), MeasurableSet B ∧ shellLaw κ n B = 0 ∧ ∀ᵐ p ∂ν, p ∈ B) ∧
    ∃ (T : ℝ) (U : Set (Gas n)), 0 < T ∧ (n:ℝ)^2 ≤ (131072:ℝ)^2*T^5 ∧
      (409600000 ≤ n → (n:ℝ) ≤ 512*T^3) ∧
      IsOpen U ∧ 0 < shellLaw κ n (U ∩ level κ n) ∧
      ∀ p ∈ U ∩ level κ n, PhysicalDamping hk ε T p := by
  have H : 2 ≤ n := by omega
  obtain ⟨prob,supp,j,e,k⟩ := obstruction H hk
  exact ⟨prob,supp,shell_invariant hk H,j,e,k,long_relaxation hn hk hε hε'⟩

end Gases.RingGas
