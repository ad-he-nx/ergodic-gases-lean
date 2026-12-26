module

public import Gases.New.MaxwellMainBlock

@[expose] public section
/-! A stationary correction of the first mode makes the terminal
amplitude exactly zero without modifying the kinetic energy. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε : ℝ} {n : ℕ}

def balanced (r ε s : ℝ) := signal r ε s - signal r ε (horizon r)

lemma exp_end (hr : 100000 ≤ r) : exp (-horizon r) ≤ 1/r^12 := by
  have hh : 0 < r := by linarith
  have he : exp (-horizon r/4) ≤ 32/r^4 := by
    rw [neg_div,exp_neg,← one_div,show 32/r^4 = 1/(horizon r/4) by unfold horizon; ring]
    exact one_div_le_one_div_of_le (by linarith [large (above hr)])
      (by linarith [Real.add_one_le_exp (horizon r/4)])
  have H := pow_le_pow_left₀ (exp_pos _).le he 4
  rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(-horizon r/4) = -horizon r by norm_num; ring] at H
  apply H.trans
  field_simp
  linarith [pow_le_pow_left₀ (by norm_num) hr 4]

lemma signal_end (hr : 100000 ≤ r) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    |signal r ε (horizon r)| ≤ 1 := by
  have hh : 0 < r := by linarith
  have ht := large (above hr)
  have he := profile_small (above hr)
    (show horizon r ∈ Icc 0 (horizon r) from ⟨by linarith,le_rfl⟩)
  rw [signal,abs_mul,abs_of_nonneg (mul_nonneg (budget_pos hr)
    (show 0 ≤ ε/2 by positivity))]
  apply le_trans (b := r^12*(1/4)*(5/2*(1/r^12)))
  · exact mul_le_mul (mul_le_mul (budget_le (above hr)) (by linarith : ε/2 ≤ 1/4)
      (by positivity) (by positivity)) (he.trans (mul_le_mul_of_nonneg_left (exp_end hr)
      (by norm_num))) (abs_nonneg _) (by positivity)
  field_simp
  norm_num

lemma corrected_large (hr : 100000 ≤ r) (hε : 0 < ε) :
    r^12*(99/200*ε) ≤ balanced r ε 0 := by
  have hh : 0 < r := by linarith
  have hz : (999:ℝ)/1000 ≤ profile r 0 := by
    simp only [profile,zero_mul,cos_zero,mul_one]
    linarith [(abs_le.mp (profile_zero (above hr))).1,cutoff_unit (above hr)]
  have he := (abs_le.mp (profile_small (above hr)
    (show horizon r ∈ Icc 0 (horizon r) from ⟨by linarith [large (above hr)],le_rfl⟩))).2
  have h₀ : profile r (horizon r) ≤ 1/1000 := by
    have hu : 1/r^12 ≤ 1/10000 := one_div_le_one_div_of_le (by norm_num)
      (by linarith [pow_le_pow_left₀ (by norm_num) hr 12])
    linarith [exp_end hr]
  have hb : (999:ℝ)/1000*r^12 ≤ budget r := by
    unfold budget
    linarith [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ r^11)]
  have hp := mul_le_mul hb (show (998:ℝ)/1000 ≤ profile r 0-profile r (horizon r)
    by linarith) (by norm_num) (budget_pos hr)
  unfold balanced signal
  linarith [mul_le_mul_of_nonneg_right hp hε.le,show 0 ≤ r^12*ε by positivity]

lemma corrected_decay (hr : 100000 ≤ r) (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc 0 (horizon r)) :
    |balanced r ε t| ≤ r^12*(3*ε*exp (-t)) := by
  have he : |profile r (horizon r)| ≤ 5/2 * exp (-t) :=
    (profile_small (above hr) ⟨ht.1.trans ht.2,le_rfl⟩).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht.2)) (by norm_num))
  have hd : |profile r t-profile r (horizon r)| ≤ 6*exp (-t) := by
    linarith [profile_small (above hr) ht,abs_sub (profile r t) (profile r (horizon r)),
      exp_pos (-t)]
  unfold balanced signal
  rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (budget_pos hr)
    (show 0 ≤ ε/2 by positivity))]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (budget_le (above hr))
    (show 0 ≤ ε/2 by positivity)) hd (abs_nonneg _) (by positivity)).trans_eq
  ring

lemma adjust_amplitude {c : ℝ} (hc : |c| ≤ 1) :
    Block 8 0 (fun _ => -c) (fun _ _ => 0) 32 := by
  have hp : 1 ≤ 8*cos (π/4) := by
    rw [cos_pi_div_four]
    linarith [one_le_sqrt.mpr (show (1:ℝ) ≤ 2 by norm_num)]
  let b := -c/(8*cos (π/4))
  have he : |b| ≤ 1 := by
    rw [show b = _ from rfl,abs_div,abs_neg,abs_of_pos (by linarith : 0 < 8*cos (π/4))]
    exact div_le_one_of_le₀ (hc.trans hp) (by linarith)
  have H := squad (arccos b) 0
  have hu : 8*cos (arccos b)*cos (π/4) = -c := by
    rw [cos_arccos (abs_le.mp he).1 (abs_le.mp he).2]
    have hn : 0 < 8*cos (π/4) := by linarith
    calc
      _ = b * (8*cos (π/4)) := by ring
      _ = -c := div_mul_cancel₀ _ hn.ne'
  simp only [hu,mul_zero,cos_zero,mul_one,OfNat.ofNat_ne_zero,not_false_eq_true,
    ne_eq,zero_pow] at H
  apply H.weaken
  intro F t
  rw [zero_add,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  have hb := duo_bdd F t 0 (arccos b)
  rw [abs_zero] at hb
  linarith

end Gases.RingGas.Maxwell
