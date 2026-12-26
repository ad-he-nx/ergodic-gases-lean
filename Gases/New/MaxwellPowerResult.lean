module

public import Gases.New.MaxwellPower
public import Gases.New.MaxwellDuality

@[expose] public section
/-! The power-window theorem. Both exponent bounds apply to one open
preparation intersected with the mechanical shell and to every individual
total-angle conditioning. Tests on this set are controlled in primal W₁. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {κ ε : ℝ}

theorem power_window (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ U : Set (Gas n),
      IsOpen U ∧
      (∀ σ : Equiv.Perm (Fin n), ∀ p : Gas n, relabel σ p ∈ U ↔ p ∈ U) ∧
      (∀ μ : Measure (Gas n), μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ) →
        ENNReal.ofReal (exp (-((200+10*|log ε|)/8)*(n:ℝ)^(4/3:ℝ))) ≤ μ (U ∩ level κ n) ∧
        μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-((n:ℝ)^(4/3:ℝ))/16))) ∧
      ∀ p ∈ U, ε/3 < (Z p 1).re ∧
        ∀ t ∈ Icc 0 ((n:ℝ)^(1/3:ℝ)/8),
          ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ 16*exp (-t) ∧
          wasserstein equilibrium (physical hk t p) ≤ 1300*(1/(1+t)+(n:ℝ)^(-(1/12:ℝ))) := by
  filter_upwards [dual_window hk hε hε'] with n hn
  intro hi
  obtain ⟨U,⟨ho,hu,hp⟩,hd⟩ := hn
  refine ⟨U,ho,hu,?_,?_⟩
  · intro μ hμ
    have h : (n:ℝ)^(4/3:ℝ) = n*(n:ℝ)^(1/3:ℝ) := by
      rw [show (4/3:ℝ) = 1+1/3 by norm_num,
        Real.rpow_add (size_pos n),Real.rpow_one]
    rw [h,show -((200+10*|log ε|)/8)*((n:ℝ)*(n:ℝ)^(1/3:ℝ)) =
      -(200+10*|log ε|)*n*window n by unfold window; ring,
      show -((n:ℝ)*(n:ℝ)^(1/3:ℝ))/16 = -(n:ℝ)*window n/2 by unfold window; ring]
    exact hp μ hμ
  intro p h
  obtain ⟨hs,ho⟩ := hd p h
  exact ⟨hs,fun t ht => ⟨(ho t ht).1,control_iff.mp (ho t ht).2⟩⟩

end Gases.RingGas.Maxwell
