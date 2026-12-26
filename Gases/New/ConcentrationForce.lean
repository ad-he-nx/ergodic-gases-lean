module

public import Gases.New.ConcentrationDamping

@[expose] public section
/-! Equilibrium bounds for the largest acceleration of any particle.
The norm on Vec n is the maximum norm. -/
noncomputable section
namespace Gases.RingGas
open Real Set MeasureTheory Filter
open scoped ENNReal

variable {n : ℕ} [NeZero n] {κ ε : ℝ}

lemma acc_power (hk : Small κ) (x : Vec n) :
    ‖acc κ x‖^2 ≤ 9 * κ^2 * max (power x 1) (power x 2) := by
  let m := max (power x 1) (power x 2)
  have hn : 0 ≤ m := (power_bound x 1).1.trans (le_max_left _ _)
  have he (k : ℝ) (h : power x k ≤ m) (θ : ℝ) : |mode x k θ| ≤ √m := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt ((mode_power x k θ).trans h)
  have h := acc_modes_bound κ x (he 1 (le_max_left _ _)) (he 2 (le_max_right _ _))
    (sqrt_nonneg _) (sqrt_nonneg _)
  rw [abs_of_pos hk.1] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  change _ = 9 * κ^2 * m
  rw [show 2*√m+√m = 3*√m by ring,mul_pow,mul_pow,sq_sqrt hn]
  ring

theorem acceleration_tail (hk : Small κ) (hn : 3 ≤ n) (hε : 0 ≤ ε) :
    shellLaw κ n {p | 3*κ*ε ≤ ‖acc κ (lift p.1)‖} ≤
      ENNReal.ofReal (128*exp (-(n:ℝ)*ε^2/8)) := by
  rw [neg_mul]
  refine le_trans (measure_mono ?_) (equilibrium_tail hk hn
    (by positivity : 0 ≤ (n:ℝ)*ε^2))
  intro p hp
  have hκ := hk.1
  have hs := (pow_le_pow_left₀ (by positivity : 0 ≤ 3*κ*ε) hp 2).trans
    (acc_power hk (lift p.1))
  rw [mul_pow,mul_pow,show (3:ℝ)^2 = 9 by norm_num] at hs
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hs (by positivity)) (Nat.cast_nonneg _)

theorem acceleration_second_moment (hk : Small κ) (hn : 3 ≤ n) :
    (∫ p, ‖acc κ (lift p.1)‖^2 ∂shellLaw κ n) ≤ 576*κ^2/(n:ℝ) := by
  haveI := shell_probability hk n
  let m := fun p : Gas n => max (power (lift p.1) 1) (power (lift p.1) 2)
  have cm : Continuous (fun x : Vec n => max (power x 1) (power x 2)) := by
    unfold power mode
    fun_prop
  have hm : Measurable m := cm.measurable.comp (lift_meas.comp measurable_fst)
  have hi : Integrable m (shellLaw κ n) := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hl := power_bound (lift p.1) 1
    have hr := power_bound (lift p.1) 2
    exact (Real.norm_of_nonneg (hl.1.trans (le_max_left _ _))).trans_le (max_le hl.2 hr.2)
  have ca : Continuous (fun x : Vec n => ‖acc κ x‖^2) := by unfold acc K; fun_prop
  have ma : Measurable (fun p : Gas n => ‖acc κ (lift p.1)‖^2) :=
    ca.measurable.comp (lift_meas.comp measurable_fst)
  have hi' := hi.const_mul (9*κ^2)
  have ha : Integrable (fun p => ‖acc κ (lift p.1)‖^2) (shellLaw κ n) :=
    hi'.mono' ma.aestronglyMeasurable (Eventually.of_forall fun p =>
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (acc_power hk (lift p.1)))
  refine (integral_mono ha hi' (fun p => acc_power hk (lift p.1))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (equilibrium_second_moment hk hn)
    (by positivity : 0 ≤ 9*κ^2)).trans_eq (by ring)

end Gases.RingGas
