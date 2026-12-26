module

public import Gases.New.MaxwellDyadicBlock

@[expose] public section
/-! Exact terminal cancellation of the first free mode. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {s : Design} (g : s.Noise) {ε : ℝ}

lemma xlarge (s : Design) : s.q ≤ s.M :=
  le_trans (reserve_big s) (by linarith [Sp s,reserve_small s])

lemma large (s : Design) : 100 ≤ s.T := s.hL.trans s.LT

lemma exp_end (s : Design) : exp (-s.T) ≤ 1/s.M := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le s.Mp ((Real.log_le_iff_le_exp s.Mp).mp s.late)

def balanced (ε t : ℝ) := signal g ε t - signal g ε (s.T)

lemma signal_end (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    |signal g ε (s.T)| ≤ 1 := by
  have hh := s.Mp
  have ht := large s
  have he := shape_small g
    (show s.T ∈ Icc 0 (s.T) from ⟨by linarith,le_rfl⟩)
  rw [signal,abs_mul,abs_of_nonneg (mul_nonneg (budget_pos s)
    (show 0 ≤ ε/2 by positivity))]
  apply le_trans (b := s.M*(1/4)*(3*(1/s.M)))
  · exact mul_le_mul (mul_le_mul (budget_le s) (by linarith : ε/2 ≤ 1/4)
      (by positivity) (by positivity)) (he.trans (mul_le_mul_of_nonneg_left (exp_end s)
      (by norm_num))) (abs_nonneg _) (by positivity)
  field_simp
  norm_num

lemma corrected_large (hε : 0 < ε) :
    s.M*(99/200*ε) ≤ balanced g ε 0 := by
  have hh := s.Mp
  have hz : (999:ℝ)/1000 ≤ shape g 0 := by
    have h := (abs_le.mp g.mass).1
    have hu : 2/s.q ≤ 1/1000 := by field_simp [s.qp]; linarith [s.big]
    simp only [shape,zero_mul,cos_zero]
    linarith
  have he := (abs_le.mp (shape_small g
    (show s.T ∈ Icc 0 (s.T) from ⟨by linarith [large s],le_rfl⟩))).2
  have h₀ : shape g (s.T) ≤ 1/1000 := by
    have hu : 1/s.M ≤ 1/10000 := one_div_le_one_div_of_le (by norm_num)
      (by linarith [s.big,xlarge s])
    linarith [exp_end s]
  have hb : (999:ℝ)/1000*s.M ≤ budget s := by
    unfold budget
    linarith [reserve_small s]
  have hp := mul_le_mul hb (show (998:ℝ)/1000 ≤ shape g 0-shape g (s.T)
    by linarith) (by norm_num) (budget_pos s)
  unfold balanced signal
  linarith [mul_le_mul_of_nonneg_right hp hε.le,show 0 ≤ s.M*ε by positivity]

lemma corrected_decay (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc 0 (s.T)) :
    |balanced g ε t| ≤ s.M*(3*ε*exp (-t)) := by
  have hh := s.Mp
  have he : |shape g (s.T)| ≤ 3 * exp (-t) :=
    (shape_small g ⟨ht.1.trans ht.2,le_rfl⟩).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht.2)) (by norm_num))
  have hd : |shape g t-shape g (s.T)| ≤ 6*exp (-t) := by
    linarith [shape_small g ht,abs_sub (shape g t) (shape g (s.T)),
      exp_pos (-t)]
  unfold balanced signal
  rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (budget_pos s)
    (show 0 ≤ ε/2 by positivity))]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (budget_le s)
    (show 0 ≤ ε/2 by positivity)) hd (abs_nonneg _) (by positivity)).trans_eq
  ring

end Gases.RingGas.Maxwell.Dyadic

