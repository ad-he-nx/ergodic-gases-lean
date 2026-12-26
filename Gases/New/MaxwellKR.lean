module

public import Gases.New.MaxwellGeneralCost

@[expose] public section
/-! No change of Wasserstein convention is needed. The dual estimates
imply the original infimum over couplings by approximation with finite
systems, finite separation, and composition of plans. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {μ : Measure Particle} [IsProbabilityMeasure μ] (hi : FirstMoment μ)
include hi

lemma general_integrable (F : Probe) : Integrable F.eval μ := by
  refine ((integrable_const 4).add hi).mono' F.cont.aestronglyMeasurable ?_
  exact ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact F.bound p.1 p.2

variable {n : ℕ} [NeZero n] {d : ℝ} {p : Gas n}

lemma general_price (p : Gas n) (Q : Transport n μ) :
    ∀ F : Probe, |test p F - ∫ x, F.eval x ∂μ| ≤ Q.price p := by
  intro F
  have hn := size_pos n
  have hb (i : Fin n) : |F.eval (label p i) - ∫ y, F.eval y ∂Q.row i| ≤
      ∫ y, cost (label p i) y ∂Q.row i := by
    have hc := integrable_const (μ := Q.row i) (F.eval (label p i))
    have hi₁ := Q.integrable (general_integrable hi F) i
    have h := norm_integral_le_of_norm_le (f := fun y => F.eval (label p i) - F.eval y)
      (Q.integrable (cost_integrable hi (label p i)) i)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact F.lip _ _)
    rwa [Real.norm_eq_abs,integral_sub hc hi₁,integral_const,probReal_univ,one_smul] at h
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  have hu := (Finset.abs_sum_le_sum_abs _ _).trans h
  rw [Finset.sum_sub_distrib,Q.integral (general_integrable hi F)] at hu
  rw [test,Transport.price,avg,inv_mul_eq_div,div_sub' hn.ne',abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right hu hn.le

lemma general_wasserstein (p : Gas n) :
    ∀ F : Probe, |test p F - ∫ x, F.eval x ∂μ| ≤ wasserstein μ p :=
  fun F => le_ciInf fun Q => general_price hi p Q F

lemma approximate_law {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ), NeZero m ∧ ∃ (q : Gas m) (Q : Transport m μ), Q.price q < ε := by
  obtain ⟨ω,hω⟩ := (Approximation.eventual_close μ hi hε).exists
  obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop (1:ℕ)).and hω).exists
  refine ⟨m,⟨by omega⟩,draw m ω,?_⟩
  by_contra! h
  exact hm'.not_ge (le_ciInf h)

theorem control_law_iff : (∀ F : Probe, |test p F - ∫ x, F.eval x ∂μ| ≤ d) ↔ wasserstein μ p ≤ d := by
  refine ⟨?_,fun h F => (general_wasserstein hi p F).trans h⟩
  intro h
  by_contra! hd
  let ε := (wasserstein μ p - d)/2
  obtain ⟨m,hm,q,Q,hQ⟩ := approximate_law hi (show 0 < ε by unfold ε; linarith)
  have he (F : Probe) : test p F - test q F ≤ d+ε := by
    linarith [(abs_le.mp (h F)).2,(abs_le.mp (general_price hi q Q F)).1]
  obtain ⟨P,hP⟩ := finite_transport he
  have hw := (wasserstein_le (glue P Q) p).trans (glue_price P Q hi p q)
  unfold ε at *
  linarith

end Gases.RingGas.Maxwell
