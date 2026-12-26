module

public import Gases.New.ConcentrationTail

@[expose] public section
/-! A finite layer-cake estimate yields an explicit bound for the joint
second moment of the two empirical harmonics in equilibrium. -/
noncomputable section
namespace Gases.RingGas.Concentration
open Real Set MeasureTheory Filter
open scoped ENNReal

variable {n : ℕ} [NeZero n] {κ : ℝ}

def step (i : ℕ) (x : Positions n) := (event n (48+8*i)).indicator (fun _ => (8:ℝ)) x

omit [NeZero n] in
lemma staircase (x : Positions n) (m : ℕ) (h : stat x ≤ 48+8*m) :
    stat x ≤ 48 + ∑ i ∈ Finset.range m, step i x := by
  induction m with
  | zero => simpa using! h
  | succ m ih =>
    rw [Finset.sum_range_succ,← add_assoc]
    by_cases hle : stat x < 48+8*m
    · have he : step m x = 0 := indicator_of_notMem
        (show x ∉ event n (48+8*m) from hle.not_ge) _
      rw [he,add_zero]
      exact ih hle.le
    have e : ∑ i ∈ Finset.range m, step i x = ∑ _ ∈ Finset.range m, (8:ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hl : (i:ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hi).le
      exact indicator_of_mem (show x ∈ event n (48+8*i) by
        change 48+8*(i:ℝ) ≤ stat x; linarith) _
    have hstep : step m x = 8 := indicator_of_mem
      (show x ∈ event n (48+8*m) from not_lt.mp hle) _
    rw [e,Finset.sum_const,Finset.card_range,nsmul_eq_mul,hstep]
    rw [Nat.cast_succ] at h
    linarith

lemma step_int (hk : Small κ) (n i : ℕ) [NeZero n] :
    Integrable (step i) (positionsLaw κ n) := by
  haveI := positions_probability hk n
  exact (integrable_const _).indicator (event_meas _ _)

private lemma geometric (i : ℕ) :
    128 * exp (-(48+8*(i:ℝ))/8) ≤ (1/2:ℝ)^i := by
  have he : exp 1 ≥ 9/4 := by
    have h := add_one_le_exp (1/2)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    nlinarith
  have H : 128 ≤ exp 6 := by
    rw [show (6:ℝ) = (6:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (128:ℝ) ≤ (9/4)^6) (pow_le_pow_left₀ (by norm_num) he 6)
  have he' : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith
  rw [show -(48+8*(i:ℝ))/8 = -6+(i:ℝ)*(-1) by ring,exp_add,exp_nat_mul,
    ← mul_assoc,exp_neg,← div_eq_mul_inv]
  exact (mul_le_of_le_one_left (by positivity) ((div_le_one (exp_pos _)).mpr H)).trans
    (pow_le_pow_left₀ (exp_pos _).le he' i)

lemma step_mean (hk : Small κ) (hn : 3 ≤ n) (i : ℕ) :
    (∫ x, step i x ∂positionsLaw κ n) ≤ 8*(1/2:ℝ)^i := by
  haveI := positions_probability hk n
  have h := positions_tail hk hn (by positivity : 0 ≤ 48+8*(i:ℝ))
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at he
  unfold step
  rw [integral_indicator (event_meas _ _),setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (he.trans (geometric i)) (by norm_num)

lemma stat_nn (x : Positions n) : 0 ≤ stat x :=
  mul_nonneg (Nat.cast_nonneg _) ((power_bound _ _).1.trans (le_max_left _ _))

theorem stat_mean (hk : Small κ) (hn : 3 ≤ n) :
    (∫ x, stat x ∂positionsLaw κ n) ≤ 64 := by
  haveI := positions_probability hk n
  have hi : Integrable stat (positionsLaw κ n) := (integrable_const (n:ℝ)).mono'
    (stat_meas n).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (stat_nn x)]; exact stat_le x)
  have hs (i : ℕ) (_ : i ∈ Finset.range n) := step_int hk n i
  have hb (x : Positions n) := staircase x n (by linarith [stat_le x,Nat.cast_nonneg (α := ℝ) n])
  have hu : (∫ x, stat x ∂positionsLaw κ n) ≤
      ∫ x, 48 + ∑ i ∈ Finset.range n, step i x ∂positionsLaw κ n :=
    integral_mono hi ((integrable_const _).add (integrable_finsetSum _ hs)) hb
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hs),integral_const,
    probReal_univ,one_smul,integral_finsetSum _ hs] at hu
  have hv := Finset.sum_le_sum (s := Finset.range n) (fun i _ => step_mean hk hn i)
  rw [← Finset.mul_sum] at hv
  linarith [sum_geometric_two_le n]

end Gases.RingGas.Concentration

namespace Gases.RingGas
open Real Set MeasureTheory Filter Concentration

/-- Mean-square concentration of both harmonics simultaneously. -/
theorem equilibrium_second_moment {n : ℕ} [NeZero n] {κ : ℝ}
    (hk : Small κ) (hn : 3 ≤ n) :
    (∫ p, max (power (lift p.1) 1) (power (lift p.1) 2) ∂shellLaw κ n) ≤ 64/(n:ℝ) := by
  have h := stat_mean hk hn
  rw [← shell_marginal,integral_map measurable_fst.aemeasurable
    (stat_meas n).aestronglyMeasurable] at h
  simp only [stat] at h
  rw [integral_const_mul,mul_comm] at h
  exact (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))).mpr h

end Gases.RingGas
