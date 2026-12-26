module

public import Gases.New.ConcentrationWeight

@[expose] public section
/-! A decomposition into strips sixteen units wide makes the density tilt
summable relative to the product tail. The constants are independent of
particle count, threshold, and coupling in the stated range. -/
noncomputable section
namespace Gases.RingGas.Concentration
open Real Set MeasureTheory Filter
open scoped ENNReal

variable {n : ℕ} [NeZero n] {κ s : ℝ}

private lemma band_estimate (hs : 0 ≤ s) :
    exp ((s+16)/100) * (8*exp (-s/4)) ≤ 16*exp (-s/8) := by
  have he : exp ((16:ℝ)/100) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  calc
    _ = 8*exp ((s+16)/100 + -s/4) := by rw [exp_add]; ring
    _ ≤ 8*exp (16/100 + -s/8) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
    _ = 8*exp (16/100) * exp (-s/8) := by rw [exp_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

private lemma next_estimate (s : ℝ) :
    32*exp (-(s+16)/8) ≤ 16*exp (-s/8) := by
  have he : exp (-2) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp 2]
  rw [show -(s+16)/8 = -2 + -s/8 by ring,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

lemma strip_mass (hk : Small κ) (hn : 3 ≤ n) (hs : 0 ≤ s) :
    massPos κ n (event n s \ event n (s+16)) ≤ ENNReal.ofReal (16*exp (-s/8)) := by
  let S := event n s \ event n (s+16)
  have hm : MeasurableSet S := (event_meas _ _).diff (event_meas _ _)
  rw [massPos,withDensity_apply _ hm]
  calc
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal (exp ((s+16)/100)) ∂uniform n :=
      lintegral_mono_ae ((ae_restrict_mem hm).mono fun x hx =>
        weight_up hk hn x (not_le.mp (show ¬s+16 ≤ stat x from hx.2)).le)
    _ = ENNReal.ofReal (exp ((s+16)/100)) * uniform n S := by rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (exp ((s+16)/100)) * ENNReal.ofReal (8*exp (-s/4)) :=
      mul_le_mul_right ((measure_mono diff_subset).trans (prior n hs)) _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (band_estimate hs)

lemma tilted_tail_aux (hk : Small κ) (hn : 3 ≤ n) (m : ℕ)
    (hs : 0 ≤ s) (h : (n:ℝ) < s + 16*m) :
    massPos κ n (event n s) ≤ ENNReal.ofReal (32*exp (-s/8)) := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero] at h
    have e : event n s = ∅ := eq_empty_of_forall_notMem
      (fun x hx => h.not_ge ((show s ≤ stat x from hx).trans (stat_le x)))
    rw [e,measure_empty]
    exact zero_le
  | succ m ih =>
    rw [Nat.cast_succ] at h
    have prev := ih (s := s+16) (by linarith) (by linarith)
    have sub : event n s ⊆ (event n s \ event n (s+16)) ∪ event n (s+16) := by
      intro x hx
      by_cases he : x ∈ event n (s+16)
      · exact Or.inr he
      exact Or.inl ⟨hx,he⟩
    refine ((measure_mono sub).trans (measure_union_le _ _)).trans ?_
    refine (add_le_add (strip_mass hk hn hs) prev).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [next_estimate s])

theorem positions_tail (hk : Small κ) (hn : 3 ≤ n) (hs : 0 ≤ s) :
    positionsLaw κ n (event n s) ≤ ENNReal.ofReal (128*exp (-s/8)) := by
  have hm := mass_lower hk hn
  have h0 := (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<1/4)).trans_le hm
  rw [positionsLaw,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_le_iff h0.ne' (mass_finite hk n)]
  have hp : (3:ℝ) ≤ n := by exact_mod_cast hn
  refine (tilted_tail_aux hk hn n hs (by linarith)).trans ?_
  refine le_trans ?_ (mul_le_mul_left hm _)
  rw [← ENNReal.ofReal_mul (by norm_num),show (1:ℝ)/4*(128*exp (-s/8)) = 32*exp (-s/8) by ring]

end Gases.RingGas.Concentration

namespace Gases.RingGas
open Real Set MeasureTheory Filter Concentration
open scoped ENNReal

/-- Under the actual zero-momentum shell law, both empirical harmonics
have a uniform sub-Gaussian tail at the natural n^(-1/2) scale. -/
theorem equilibrium_tail {n : ℕ} [NeZero n] {κ s : ℝ} (hk : Small κ) (hn : 3 ≤ n) (hs : 0 ≤ s) :
    shellLaw κ n {p | s ≤ (n:ℝ) * max (power (lift p.1) 1) (power (lift p.1) 2)} ≤
      ENNReal.ofReal (128*exp (-s/8)) := by
  have h := positions_tail hk hn hs
  rw [← shell_marginal,Measure.map_apply measurable_fst (event_meas _ _)] at h
  exact h

end Gases.RingGas
