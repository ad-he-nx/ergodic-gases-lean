module

public import Gases.New.MaxwellLongBlock

@[expose] public section
/-! Exact terminal cancellation of the first free mode. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (g : Scale) {ε : ℝ}

def balanced (ε s : ℝ) := signal g ε s - signal g ε (horizon g)

lemma signal_end (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    |signal g ε (horizon g)| ≤ 1 := by
  have hh := Np g
  have ht := large g
  have he := profile_small g
    (show horizon g ∈ Icc 0 (horizon g) from ⟨by linarith,le_rfl⟩)
  rw [signal,abs_mul,abs_of_nonneg (mul_nonneg (budget_pos g)
    (show 0 ≤ ε/2 by positivity))]
  apply le_trans (b := g.N*(1/4)*(5/2*(1/g.N)))
  · exact mul_le_mul (mul_le_mul (budget_le g) (by linarith : ε/2 ≤ 1/4)
      (by positivity) (by positivity)) (he.trans (mul_le_mul_of_nonneg_left (exp_end g)
      (by norm_num))) (abs_nonneg _) (by positivity)
  field_simp
  norm_num

lemma corrected_large (hε : 0 < ε) :
    g.N*(99/200*ε) ≤ balanced g ε 0 := by
  have hh := Np g
  have hz : (999:ℝ)/1000 ≤ profile g 0 := by
    simp only [profile,zero_mul,cos_zero,mul_one]
    linarith [(abs_le.mp (profile_zero g)).1,tiny g]
  have he := (abs_le.mp (profile_small g
    (show horizon g ∈ Icc 0 (horizon g) from ⟨by linarith [large g],le_rfl⟩))).2
  have h₀ : profile g (horizon g) ≤ 1/1000 := by
    have hu : 1/g.N ≤ 1/10000 := one_div_le_one_div_of_le (by norm_num)
      (by linarith [g.largeq,xlarge g])
    linarith [exp_end g]
  have hb : (999:ℝ)/1000*g.N ≤ budget g := by
    unfold budget
    linarith [reserve_small g]
  have hp := mul_le_mul hb (show (998:ℝ)/1000 ≤ profile g 0-profile g (horizon g)
    by linarith) (by norm_num) (budget_pos g)
  unfold balanced signal
  linarith [mul_le_mul_of_nonneg_right hp hε.le,show 0 ≤ g.N*ε by positivity]

lemma corrected_decay (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc 0 (horizon g)) :
    |balanced g ε t| ≤ g.N*(3*ε*exp (-t)) := by
  have hh := Np g
  have he : |profile g (horizon g)| ≤ 5/2 * exp (-t) :=
    (profile_small g ⟨ht.1.trans ht.2,le_rfl⟩).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht.2)) (by norm_num))
  have hd : |profile g t-profile g (horizon g)| ≤ 6*exp (-t) := by
    linarith [profile_small g ht,abs_sub (profile g t) (profile g (horizon g)),
      exp_pos (-t)]
  unfold balanced signal
  rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (budget_pos g)
    (show 0 ≤ ε/2 by positivity))]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (budget_le g)
    (show 0 ≤ ε/2 by positivity)) hd (abs_nonneg _) (by positivity)).trans_eq
  ring

end Gases.RingGas.Maxwell.Long
