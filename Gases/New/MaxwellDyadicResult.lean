module

public import Gases.New.MaxwellDyadicPhysical

@[expose] public section
/-! Every exponent strictly below 1, including the claimed error
power, the two probability bounds and the physical-time consequences. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {α ε κ : ℝ} {a : ℕ → ℝ} {n : ℕ}

theorem powers_explicit (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ U : Set (Gas n),
      IsOpen U ∧
      (∀ σ : Equiv.Perm (Fin n), ∀ p : Gas n, relabel σ p ∈ U ↔ p ∈ U) ∧
      (∀ μ : Measure (Gas n), μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ) →
        ENNReal.ofReal (exp (-((200+10*|log ε|)/8)*(n:ℝ)^(1+α))) ≤ μ (U ∩ level κ n) ∧
        μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-((n:ℝ)^(1+α))/16))) ∧
      ∀ p ∈ U, ε/3 < (Z p 1).re ∧
        ∀ t ∈ Icc 0 ((n:ℝ)^α/8),
          ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ 16*exp (-t) ∧
          wasserstein equilibrium (physical hk t p) ≤
            16000*(1/(1+t)+(n:ℝ)^(-(min (α/2) ((1-α)/5)))) := by
  filter_upwards [powers hk hε hε' ha ha'] with n hn
  intro hi
  obtain ⟨U,ho,hu,hp,hd⟩ := hn
  refine ⟨U,ho,hu,?_,hd⟩
  intro μ hμ
  rw [Real.rpow_add (size_pos n),Real.rpow_one,
    show -((200+10*|log ε|)/8)*((n:ℝ)*(n:ℝ)^α) =
      -(200+10*|log ε|)*n*Long.extent α n by unfold Long.extent; ring,
    show -((n:ℝ)*(n:ℝ)^α)/16 = -(n:ℝ)*Long.extent α n/2 by unfold Long.extent; ring]
  exact hp μ hμ

lemma tolerance_limit (hα : 0 < α) (ha : Tendsto a atTop atTop) (ha' : α < 1) :
    Tendsto (fun n => tolerance α n (a n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)^(-precision α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (precision_pos hα ha')).comp tendsto_natCast_atTop_atTop
  simpa only [zero_add,mul_zero] using! ((inverse_limit ha).add hh).const_mul 16000

lemma tolerance_mono {t s : ℝ} (n : ℕ) (α : ℝ) (hs : 0 ≤ s) (h : s ≤ t) :
    tolerance α n t ≤ tolerance α n s := by
  unfold tolerance
  gcongr

theorem powers_predictions (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : 0 < α) (ha' : α < 1) :
    ∃ U : ∀ n : ℕ, Set (Gas n),
      (∀ᶠ n in atTop, ∀ [NeZero n], Long.Relaxation hk ε (Long.extent α n) (tolerance α n) (U n)) ∧
      PhysicalPredictions hk (fun n => U n ∩ level κ n) (Long.extent α) :=
  Long.select_family (powers hk hε hε' ha ha') (fun _ h => tolerance_limit ha h ha')
    (fun n _ _ hs h => tolerance_mono n α hs h)

end Gases.RingGas.Maxwell.Dyadic


