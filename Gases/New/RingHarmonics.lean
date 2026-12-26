module

public import Gases.Models

public import Gases.New.RingAligned
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
/-! Complex formulation of the two forced spatial harmonics. -/
noncomputable section
namespace Gases.RingGas
open Real MeasureTheory Metric Set
open scoped ENNReal
variable {n : ℕ} {κ ε T : ℝ}

lemma observable_re (p : Gas n) (k : ℕ) (θ : ℝ) :
    observable p k θ = (Z p k * Complex.exp ((θ:ℂ)*Complex.I)).re := by
  rw [Z,mul_assoc,Finset.sum_mul]
  simp only [← Complex.exp_add,←add_mul,←Complex.ofReal_add]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  simp only [Complex.exp_ofReal_mul_I_re,observable,mode]

lemma observable_max (p : Gas n) (k : ℕ) :
    observable p k (-(Z p k).arg) = ‖Z p k‖ := by
  let z := Z p k
  have he : z * Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) = (‖z‖ : ℂ) := by
    conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc,←Complex.exp_add,←add_mul,Complex.ofReal_neg,add_neg_cancel,zero_mul,
      Complex.exp_zero,mul_one]
  rw [observable_re,he,Complex.ofReal_re]

variable [NeZero n]

theorem RotatedDamping.moduli {hk : Small κ} {p : Gas n} (h : RotatedDamping hk ε T p)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖Z (physical hk s p) 1‖ + ‖Z (physical hk s p) 2‖ ≤ 10*exp (-s) := by
  have H := h.2 s hs (-(Z (physical hk s p) 1).arg) (-(Z (physical hk s p) 2).arg)
  rwa [observable_max,observable_max,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)] at H

theorem harmonic_preparations (hn : 64000000 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (hlarge : 600 < ε*n) :
    ∃ (T : ℝ) (U : Set (Gas n)), 0 < T ∧ T^3 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 512*T^3 ∧
      IsOpen U ∧
      (∀ μ : Measure (Gas n), μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ) →
        ENNReal.ofReal (exp (-(40+2*|log ε|)*n*T)) ≤ μ (U ∩ level κ n) ∧
        μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-(n:ℝ)*T/2))) ∧
      ∀ p ∈ U, ε/3 < (Z p 1).re ∧ ∀ t ∈ Icc 0 T,
        ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ 10*exp (-t) := by
  obtain ⟨S,U,hs,hs',hs'',hu,hμ,h⟩ := prepared_modes hn hk hε hε' hlarge
  refine ⟨S,U,hs,hs',hs'',hu,hμ,fun p hp => ?_⟩
  exact ⟨by simpa [observable_re] using! (h p hp).1,fun t ht => (h p hp).2.moduli ht⟩

end Gases.RingGas
