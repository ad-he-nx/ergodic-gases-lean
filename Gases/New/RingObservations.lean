module

public import Gases.Models

public import Gases.New.RingScattering
public import Gases.New.Sampling
public import Gases.New.SamplingPlan

@[expose] public section
/-! Ordered observations of distinct labels versus independent draws from
a comparison system. The estimated reference can be freely streaming. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
variable {m k : ℕ} [NeZero n] [NeZero m] {L B T : ℝ}

theorem observations (p : Gas n) (q : Gas m) (hkn : k ≤ n)
    (F : (Fin k → Angle × ℝ) → ℝ) (hB : ∀ x, |F x| ≤ B) (hL : 0 < L)
    (hlip : ∀ x y, |F x - F y| ≤ L * ∑ i, (dist (x i).1 (y i).1 + |(x i).2 - (y i).2|)) :
    |sampleDistinct (observe F p) - sampleAll (observe F q)| ≤
      ((k:ℝ)*(k-1)/n)*B + k*L*W₁ p q := by
  apply (abs_sub_le _ (sampleAll (observe F p)) _).trans
  exact add_le_add (sample_difference hkn _ (fun i => hB _))
    (product_test p q (observe F p) (observe F q) hL (fun i j => hlip _ _))

/-- Uniform in the observation, number of labels and time. The comparison
is with the product of the empirical free-flight law at the same time. -/
theorem scattering_observations (hk : Small κ) {p : Gas n}
    (modes : ∀ s ∈ Icc 0 T, ‖Z (physical hk s p) 1‖ + ‖Z (physical hk s p) 2‖ ≤ 16*exp (-s)) :
    ∃ z : State n, physical hk T p = cover (free z T) ∧
      ∀ t ∈ Icc 0 T, W₁ (physical hk t p) (cover (free z t)) ≤ 64*κ*exp (-t) ∧
      ∀ k ≤ n, ∀ (F : (Fin k → Angle × ℝ) → ℝ) (B L : ℝ), (∀ x, |F x| ≤ B) → 0 < L →
      (∀ x y, |F x - F y| ≤ L * ∑ i, (dist (x i).1 (y i).1 + |(x i).2 - (y i).2|)) →
      |sampleDistinct (observe F (physical hk t p)) - sampleAll (observe F (cover (free z t)))| ≤
        ((k:ℝ)*(k-1)/n)*B + k*L*(64*κ*exp (-t)) := by
  obtain ⟨z,hz,h⟩ := scattering hk modes
  refine ⟨z,hz,fun t ht => ⟨(h t ht).2,?_⟩⟩
  intro k hkn F b l hb hl hlip
  exact (observations _ _ hkn F hb hl hlip).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h t ht).2 (by positivity)))

end Gases.RingGas
