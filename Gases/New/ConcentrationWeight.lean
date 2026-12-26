module

public import Gases.New.ConcentrationPrior

@[expose] public section
/-! Pointwise control of the microcanonical tilt by the two empirical
powers, and a uniform lower bound for its partition function. -/
noncomputable section
namespace Gases.RingGas.Concentration
open Real Set MeasureTheory Filter
open scoped ENNReal

variable {n : ℕ} [NeZero n] {κ s : ℝ}

lemma log_bounds (hk : Small κ) (hn : 3 ≤ n) (x : Positions n) :
    -(stat x/100) ≤ ((n:ℝ)-3)/2 * log (available κ (lift x)) ∧
    ((n:ℝ)-3)/2 * log (available κ (lift x)) ≤ stat x/100 := by
  let a := available κ (lift x)
  let m := max (power (lift x) 1) (power (lift x) 2)
  have h1 : power (lift x) 1 ≤ m := le_max_left _ _
  have h2 : power (lift x) 2 ≤ m := le_max_right _ _
  have p1 := (power_bound (lift x) 1).1
  have p2 := (power_bound (lift x) 2).1
  have hm := p1.trans h1
  have ha : 0 < a := available_pos hk _
  have hl : 1/2 ≤ a := by
    unfold a
    linarith [(available_bound hk (lift x)).1,hk.2]
  have hu : a - 1 ≤ m/100 ∧ 1-a ≤ m/100 := by
    have H := mul_le_mul_of_nonneg_right hk.2 hm
    have l := mul_le_mul_of_nonneg_left (show contrast (lift x) ≤ m by
      unfold contrast; linarith) hk.1.le
    have u := mul_le_mul_of_nonneg_left (show -m ≤ contrast (lift x) by
      unfold contrast; linarith) hk.1.le
    unfold a available
    constructor <;> linarith
  have hlog : -(m/50) ≤ log a := by
    apply le_trans _ (one_sub_inv_le_log_of_pos ha)
    have h : a⁻¹ ≤ 1 + m/50 := by
      rw [inv_le_iff_one_le_mul₀ ha]
      nlinarith [hu.2,mul_le_mul_of_nonneg_left hl hm]
    linarith
  have hlog' : log a ≤ m/100 := (log_le_sub_one_of_pos ha).trans hu.1
  have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 ≤ ((n:ℝ)-3)/2 := by linarith
  change -((n:ℝ)*m/100) ≤ ((n:ℝ)-3)/2 * log a ∧
    ((n:ℝ)-3)/2 * log a ≤ (n:ℝ)*m/100
  constructor
  · linarith [mul_le_mul_of_nonneg_left hlog h0]
  linarith [mul_le_mul_of_nonneg_left hlog' h0,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hm]

lemma weight_eq (hk : Small κ) (x : Positions n) :
    weight κ x = ENNReal.ofReal (exp (((n:ℝ)-3)/2 * log (available κ (lift x)))) := by
  rw [weight,Real.rpow_def_of_pos (available_pos hk _),mul_comm]

lemma weight_low (hk : Small κ) (hn : 3 ≤ n) (x : Positions n) (hx : stat x ≤ 32) :
    ENNReal.ofReal (1/2) ≤ weight κ x := by
  rw [weight_eq hk]
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (by linarith [(log_bounds hk hn x).1]) (add_one_le_exp _)

lemma weight_up (hk : Small κ) (hn : 3 ≤ n) (x : Positions n) (hx : stat x ≤ s) :
    weight κ x ≤ ENNReal.ofReal (exp (s/100)) := by
  rw [weight_eq hk]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ((log_bounds hk hn x).2.trans
    (div_le_div_of_nonneg_right hx (by norm_num))))

lemma prior_small (n : ℕ) [NeZero n] :
    uniform n (event n 32) ≤ ENNReal.ofReal (1/2) := by
  refine (prior n (by norm_num : (0:ℝ) ≤ 32)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show -(32:ℝ)/4 = -(4+4) by norm_num,exp_neg,exp_add,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  nlinarith [add_one_le_exp 4]

theorem mass_lower (hk : Small κ) (hn : 3 ≤ n) :
    ENNReal.ofReal (1/4) ≤ massPos κ n univ := by
  let S := (event n 32)ᶜ
  have hm : MeasurableSet S := (event_meas n 32).compl
  have hu : ENNReal.ofReal (1/2) ≤ uniform n S := by
    unfold S
    rw [measure_compl (event_meas n 32) (measure_ne_top _ _),measure_univ]
    refine le_trans ?_ (tsub_le_tsub_left (prior_small n) 1)
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  have he : ENNReal.ofReal (1/4) ≤ ∫⁻ _ in S, ENNReal.ofReal (1/2) ∂uniform n := by
    rw [setLIntegral_const,show (1:ℝ)/4 = (1/2)*(1/2) by norm_num,
      ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right hu _
  refine le_trans ?_ (measure_mono (subset_univ S))
  rw [massPos,withDensity_apply _ hm]
  exact he.trans (lintegral_mono_ae ((ae_restrict_mem hm).mono fun x hx =>
    weight_low hk hn x (not_le.mp (show ¬32 ≤ stat x from hx)).le))

lemma mass_finite (hk : Small κ) (n : ℕ) [NeZero n] : massPos κ n univ ≠ ∞ := by
  haveI := positions_probability hk n
  have h : positionsLaw κ n univ = 1 := measure_univ
  intro ht
  simp [positionsLaw,ht] at h

end Gases.RingGas.Concentration
