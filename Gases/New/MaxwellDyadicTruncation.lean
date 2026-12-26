module

public import Gases.New.MaxwellDyadicConvolution

@[expose] public section
/-! The cutoff for the initial Gaussian sum is q. Its small omitted
tail is needed only up to q²/8. Beyond that point the independent
increments themselves force the full characteristic function small. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Design
variable (s : Design)

def omitted := Long.cells s.g \ s.box s.q

lemma base_add (f : ℝ → ℝ) :
    s.base f + ∑ j ∈ s.omitted, Long.wt s.g j * f (step s.h j) =
      ∑ j ∈ Long.cells s.g, Long.wt s.g j * f (step s.h j) :=
  by rw [add_comm]; exact Finset.sum_sdiff s.box_sub

lemma tail_exp (j : ℤ) (hj : j ∈ s.omitted) :
    Long.wt s.g j ≤ exp (-2*s.L) * (s.h * envelope s.h j) := by
  have hx : s.q ≤ |step s.h j| := (lt_of_not_ge
    (fun h => (Finset.mem_sdiff.mp hj).2 ((s.box_iff _ _).mpr h))).le
  have he : bell (step s.h j) ≤ exp (-2*s.L) * exp (-|step s.h j|) := by
    have hu : 100 ≤ |step s.h j| := by linarith [s.big]
    rw [bell,←exp_add,exp_le_exp,L]
    nlinarith [sq_abs (step s.h j),pow_le_pow_left₀ s.qp.le hx 2]
  change s.h * (pref * bell (step s.h j)) ≤ _
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (exp_pos _).le pref_le).trans he) s.hp.le).trans_eq
  rw [envelope,step,abs_mul,abs_of_pos s.hp,neg_mul s.h,mul_comm s.h |(j:ℝ)|]
  ring

lemma tail_mass :
    ∑ j ∈ s.omitted, Long.wt s.g j ≤ 3 * exp (-2*s.L) := by
  apply (Finset.sum_le_sum s.tail_exp).trans
  rw [← Finset.mul_sum,←Finset.mul_sum,mul_comm 3]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  obtain ⟨he,hb⟩ := env_sum s.hp
  apply (mul_le_mul_of_nonneg_left
    (he.sum_le_tsum s.omitted fun _ _ => (exp_pos _).le) s.hp.le).trans
  exact hb.trans (by linarith [show s.h ≤ 1 from Long.ml s.g])

lemma mass : |s.base (fun _ => 1) - 1| ≤ 2/s.q := by
  have H := s.base_add (fun _ => 1)
  simp only [mul_one] at H
  have h₁ := Long.profile_zero s.g
  have ht : 1/(s.g.q*s.g.R) ≤ 1/s.q :=
    one_div_le_one_div_of_le s.qp (le_mul_of_one_le_right s.qp.le s.R1)
  have he : 3*exp (-2*s.L) ≤ 1/s.q := by
    rw [show -2*s.L = -(2*s.L) by ring,exp_neg,←div_eq_mul_inv,
      div_le_div_iff₀ (exp_pos _) s.qp]
    have h := add_one_le_exp (2*s.L)
    unfold L at *
    nlinarith [s.big]
  have hl : 0 ≤ ∑ j ∈ s.omitted, Long.wt s.g j :=
    Finset.sum_nonneg fun _ _ => (Long.wtpos _ _).le
  have hu := abs_le.mp (h₁.trans ht)
  rw [abs_le]
  constructor <;> linarith [s.tail_mass,show 2/s.q = 2*(1/s.q) by ring]

lemma second : s.base (fun x => x^2) ≤ 1 + 10/s.q := by
  have he : 10/(s.g.q*s.g.R) ≤ 10/s.q :=
    div_le_div_of_nonneg_left (by norm_num) s.qp (le_mul_of_one_le_right s.qp.le s.R1)
  apply le_trans _ (add_le_add le_rfl he)
  apply le_trans _ (Long.weighted_energy s.g)
  exact Finset.sum_le_sum_of_subset_of_nonneg s.box_sub
    fun _ _ _ => mul_nonneg (Long.wtpos _ _).le (sq_nonneg _)

lemma profile_low {t : ℝ} (ht : t ∈ Icc 0 s.L) :
    |s.base (fun v => cos (t*v))| ≤ 3*exp (-t) := by
  have h := Long.profile_small s.g (show t ∈ Icc 0 s.T from ⟨ht.1,ht.2.trans s.LT⟩)
  have he : 3*exp (-2*s.L) ≤ 1/2 * exp (-t) := by
    have hu : 3*exp (-s.L) ≤ 1/2 := by
      rw [exp_neg,mul_inv_le_iff₀ (exp_pos _)]
      linarith [s.hL,add_one_le_exp s.L]
    rw [show -2*s.L = -s.L + -s.L by ring,exp_add,←mul_assoc]
    exact mul_le_mul hu (exp_le_exp.mpr (neg_le_neg ht.2)) (exp_pos _).le (by norm_num)
  rw [eq_sub_of_add_eq (s.base_add (fun v => cos (t*v)))]
  apply (abs_sub _ _).trans
  refine le_trans (add_le_add h (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_))
    (show 5/2 * exp (-t) + 1/2 * exp (-t) ≤ 3*exp (-t) by linarith)
  apply le_trans _ (s.tail_mass.trans he)
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_pos (Long.wtpos _ _)]
  exact mul_le_of_le_one_right (Long.wtpos _ _).le (abs_cos_le_one _)

end Design
end Gases.RingGas.Maxwell.Dyadic
