module

public import Gases.New.ScatterForce
public import Gases.New.ScatterGrowth

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

namespace Solution
variable {ν : Measure (Ticket n)} [IsProbabilityMeasure ν] (A B : Solution ν κ) {a b c w : ℝ}
lemma change_mean {D E : ℝ → Ticket n → ℝ} (hd : Good ν D) (he : Good ν E)
    (hab : a ≤ b) (h : ∀ z, |D b z - D a z| ≤ ∫ t in a..b, E t z) :
    |mean ν D b - mean ν D a| ≤ ∫ t in a..b, mean ν E t := by
  rw [← he.integrate hab,mean,mean,←integral_sub (hd.int b) (hd.int a),←Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (he.swap_i hab) (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact h z)

def total (w : ℝ) (t : ℝ) := mean ν (A.dxErr B) t + w * mean ν (A.dvErr B) t

lemma total_change (hw : 0 ≤ w) (hwc : 1 ≤ w*c)
    (hl : w*(10*|κ|) ≤ c) (a b : ℝ) (hab : a ≤ b) :
    |A.total B w b - A.total B w a| ≤ ∫ t in a..b, c * A.total B w t := by
  have hu := change_mean (A.goodX B) (A.goodV B) hab fun z => A.x_change B z hab
  have hv := change_mean (A.goodV B) (A.goodA B) hab fun z => A.v_change B z hab
  unfold total
  rw [add_sub_add_comm,←mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hw]
  apply (add_le_add hu (mul_le_mul_of_nonneg_left hv hw)).trans
  have v := (A.goodV B).avg
  have x := (A.goodX B).avg
  have d := (A.goodA B).avg
  rw [←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (v.intervalIntegrable a b)
      ((show Continuous (fun t => w * mean ν (A.daErr B) t) from continuous_const.mul d).intervalIntegrable a b)]
  refine intervalIntegral.integral_mono_on hab ?_ ?_ ?_
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  intro t _
  have he := mul_le_mul_of_nonneg_left (A.force_mean B t) hw
  have hy := mul_le_mul_of_nonneg_right hl ((A.goodX B).nonneg t)
  have hz := mul_le_mul_of_nonneg_right hwc ((A.goodV B).nonneg t)
  linarith
theorem stability (hw : 0 ≤ w) (hc : 0 ≤ c) (hwc : 1 ≤ w*c)
    (hl : w*(10*|κ|) ≤ c) (ht : 0 ≤ t) :
    A.total B w t ≤ A.total B w 0 * exp (c*t) ∧
    A.total B w 0 ≤ A.total B w t * exp (c*t) := by
  have ha : Continuous (A.total B w) :=
    (A.goodX B).avg.add (continuous_const.mul (A.goodV B).avg)
  have hn (s : ℝ) : 0 ≤ A.total B w s :=
    add_nonneg ((A.goodX B).nonneg s) (mul_nonneg hw ((A.goodV B).nonneg s))
  simpa only [sub_zero] using! bidirectional ha hn hc ht (A.total_change B hw hwc hl)

theorem forward (hk : Small κ) (ht : 0 ≤ t) :
    A.total B 1 t ≤ A.total B 1 0 * exp t := by
  simpa only [one_mul] using! (A.stability B (show (0:ℝ) ≤ 1 by norm_num)
    (show (0:ℝ) ≤ 1 by norm_num) (by norm_num) (by linarith [hk.abs_le]) ht).1

theorem backward (hk : Small κ) (ht : 0 ≤ t) :
    A.total B 1 0 ≤ 3 * A.total B 1 t * exp (t/3) := by
  have h := (A.stability B (show (0:ℝ) ≤ 3 by norm_num)
    (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num) (by linarith [hk.abs_le]) ht).2
  rw [show (1:ℝ)/3*t=t/3 by ring] at h
  exact le_trans (show A.total B 1 0 ≤ A.total B 3 0 by
    unfold total; linarith [(A.goodV B).nonneg 0])
    (h.trans (mul_le_mul_of_nonneg_right (by
      unfold total; linarith [(A.goodX B).nonneg t]) (exp_pos _).le))

end Solution
end Gases.RingGas.Scattering

