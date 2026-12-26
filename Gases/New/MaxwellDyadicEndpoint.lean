module

public import Gases.Models

public import Gases.New.MaxwellDyadicResult

@[expose] public section
/-! A single nearly linear time window. Its endpoint dominates every
fixed sublinear power and carries uniform predictions for sampling
with or without replacement, on the whole shell or at any angle. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {α ε κ : ℝ}

lemma density_grows : Tendsto densityScale atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)

lemma fit :
    ∀ᶠ n : ℕ in atTop, ∃ s : Design, (n:ℝ) = s.M ∧ s.T = endpoint n ∧
      s.q = densityScale n := by
  filter_upwards [density_grows.eventually (eventually_ge_atTop 100000),
    density_grows.eventually (eventually_ge_atTop moment₁₀),
    log_dom (by norm_num : (0:ℝ)<1/7)] with n hq hm hc
  let q := densityScale n
  let R := √((n:ℝ)/(32*q^5))
  have hh : 100000 ≤ q := hq
  have hp : 0 < q := by linarith
  have hr : R^2 = (n:ℝ)/(32*q^5) := Real.sq_sqrt (by positivity)
  have he : (2*q)^7 ≤ (n:ℝ) := by
    have hu : 2*q ≤ (n:ℝ)^(1/7:ℝ) := by unfold q densityScale; linarith
    have h := pow_le_pow_left₀ (by positivity) hu 7
    rwa [← rpow_mul_natCast (Nat.cast_nonneg _),
      show (1/7:ℝ) * ↑(7:ℕ) = 1 by norm_num,rpow_one] at h
  have hf : q ≤ R := by
    have h : q^2 ≤ R^2 := by
      rw [hr,le_div_iff₀ (by positivity)]
      linarith [show 0 ≤ q^7 by positivity]
    exact le_of_sq_le_sq h (Real.sqrt_nonneg _)
  have hroom : 32*q^5 * R^2 ≤ (n:ℝ) := by
    rw [hr,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨s,h,hT,hu⟩ := realize hh (hm.trans hf) hf hroom le_rfl
  refine ⟨s,h,hT.trans ?_,hu⟩
  rw [hr]
  change (n:ℝ)/(32*q^5)/8 = (n:ℝ)/(256*q^5)
  ring

lemma dominates (hα : α < 1) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^α ≤ endpoint n := by
  let β := (1-α)/10
  have hb : 0 < β := by unfold β;linarith
  have hg := Long.growing (show 0 < 5*β by positivity)
  filter_upwards [log_dom hb,hg.eventually (eventually_ge_atTop (256*|C|)),
    density_grows.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop (1:ℕ)] with n hq hc hd hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : densityScale n ≤ (n:ℝ)^β := by
    unfold densityScale at *
    linarith
  rw [endpoint,le_div_iff₀ (by positivity),
    show C * (n:ℝ)^α * (256*densityScale n^5) =
      256*C*((n:ℝ)^α * densityScale n^5) by ring]
  apply le_trans (mul_le_mul (by linarith [le_abs_self C] : 256*C ≤ (n:ℝ)^(5*β))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le he 5)
      (by positivity : 0 ≤ (n:ℝ)^α)) (by positivity) (by positivity))
  rw [←rpow_mul_natCast hp.le,←rpow_add hp,←rpow_add hp,
    show 5*β+(α+β*↑(5:ℕ))=1 by unfold β;push_cast;ring,rpow_one]

theorem near_linear (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ U : Set (Gas n),
      Long.Relaxation hk ε (endpoint n) (error n) U := by
  have hL : Tendsto (fun n : ℕ => ε*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [fit,eventually_ge_atTop 4096,
    hL.eventually (eventually_gt_atTop 600)] with n hs hn hl
  intro inst
  obtain ⟨s,hg,hT,hu⟩ := hs
  have h := finite s hg hn hk hε hε' hl
  rw [hT,hu] at h
  exact h

theorem near_predictions (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ U : ∀ n : ℕ, Set (Gas n),
      (∀ᶠ n in atTop, ∀ [NeZero n], Long.Relaxation hk ε (endpoint n) (error n) (U n)) ∧
      PhysicalPredictions hk (fun n => U n ∩ level κ n) endpoint := by
  apply Long.select_family (near_linear hk hε hε')
  · intro a ha
    have hh := density_grows.inv_tendsto_atTop.const_mul (5804:ℝ)
    have h := (inverse_limit ha).const_mul (138:ℝ)
    simpa only [error,div_eq_mul_inv,one_mul,mul_zero,zero_add] using! hh.add h
  intro n s t hs h
  unfold error
  gcongr

end Gases.RingGas.Maxwell.Dyadic
