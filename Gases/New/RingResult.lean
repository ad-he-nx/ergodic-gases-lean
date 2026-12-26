module

public import Gases.New.RingShell
public import Gases.New.RingDecay

@[expose] public section
/-! Finite-particle damping on the exact shell of the growing ring. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Dynamics Set
variable {κ ε : ℝ} {n : ℕ} [NeZero n]

theorem obstruction (hn : 2 ≤ n) (hk : Small κ) :
    IsProbabilityMeasure (shellLaw κ n) ∧
    (∀ᵐ p ∂shellLaw κ n, p ∈ level κ n) ∧
    (shellLaw κ n).map J = AddCircle.haarAddCircle ∧
    ¬SetErgodic (shellLaw κ n) (physical hk) ∧
    ∀ ν : Measure (Gas n), (∀ᵐ p ∂ν, p ∈ level κ n) → SetErgodic ν (physical hk) →
      ∃ B : Set (Gas n), MeasurableSet B ∧ shellLaw κ n B = 0 ∧ ∀ᵐ p ∂ν, p ∈ B := by
  haveI hp := shell_probability hk n
  exact ⟨hp,shell_support hk hn,angle_uniform hk (shell_marginal κ),
    not_ergodic hk (shell_marginal κ) (shell_support hk hn),
    fun _ => null_components hk (shell_marginal κ)⟩

theorem relaxation (hn : 128 ≤ n) (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ (T : ℝ) (U : Set (Gas n)), 0 < T ∧ (n:ℝ) ≤ 512*T^4 ∧
      IsOpen U ∧ 0 < shellLaw κ n (U ∩ level κ n) ∧
      ∀ p ∈ U ∩ level κ n, PhysicalDamping hk ε T p := by
  obtain ⟨T,U,hT,ht,hu,he,hp⟩ := physical_damping hn hk hε hε'
  have heq : (U ∩ level κ n : Set (Gas n)) =ᵐ[shellLaw κ n] U := by
    filter_upwards [shell_support hk (by omega : 2 ≤ n)] with p h
    exact and_iff_left h
  exact ⟨T,U,hT,ht,hu,by rw [measure_congr heq]; exact shell_open_pos hk hu he,
    fun p h => hp p h.1⟩

end Gases.RingGas
