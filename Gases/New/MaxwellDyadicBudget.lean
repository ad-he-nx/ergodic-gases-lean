module

public import Gases.New.MaxwellDyadicControl

@[expose] public section
/-! The integer velocity counts fit into the prescribed mass and energy.
The reserve is N/q and pays for all lattice rounding. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (s : Design)

def spare := s.M/s.q
lemma Sp : 0 < spare s := div_pos s.Mp s.qp

lemma reserve : 32*s.q^4*s.R^2 ≤ spare s := by
  rw [spare,le_div_iff₀ s.qp]
  convert! s.room using 1
  change _ = 32*s.q^5*s.R^2
  ring

lemma reserve_big : s.q ≤ spare s :=
  by
    have hh := s.qp
    have he := pow_le_pow_right₀ s.q1 (show 1 ≤ 4 by decide)
    rw [pow_one] at he
    apply le_trans _ (reserve s)
    exact le_trans (by linarith : s.q ≤ 32*s.q^4)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ s.R1))

lemma cost_card : ((s.box (2*s.q)).card:ℝ)*(2*s.q)^2 ≤ 3*spare s := by
  have hh := s.qp
  have he := mul_le_mul_of_nonneg_right s.card (by positivity : 0 ≤ (2*s.q)^2)
  linarith [reserve s,Sp s]

def budget := s.M - 100*spare s
variable {s} (g : s.Noise)
def desired (j : ℤ) := budget s * g.wt j / 8
def qty (j : ℤ) := 8*allot (desired g j)
def used := ∑ j ∈ s.box (2*s.q), qty g j
def spent := ∑ j ∈ s.box (2*s.q), (qty g j : ℝ)*(step s.h j)^2

variable (s)
lemma budget_le : budget s ≤ s.M := by unfold budget; linarith [Sp s]

lemma reserve_small : 100000 * spare s ≤ s.M := by
  rw [spare,← mul_div_assoc,div_le_iff₀ (s.qp),mul_comm]
  exact mul_le_mul_of_nonneg_left s.big (s.Mp).le

lemma budget_pos : 0 ≤ budget s := by
  unfold budget
  linarith [Sp s,reserve_small s]

variable {s}
lemma ds_pos (j : ℤ) : 0 ≤ desired g j :=
  div_nonneg (mul_nonneg (budget_pos s) (g.wt_nonneg j)) (by norm_num)

lemma qty_lim (j : ℤ) :
    budget s * g.wt j ≤ (qty g j:ℝ) ∧ (qty g j:ℝ) ≤ budget s * g.wt j + 8 := by
  have H := allot_low (desired g j)
  have K := allot_hi _ (ds_pos g j)
  rw [qty,Nat.cast_mul,Nat.cast_ofNat]
  unfold desired at *
  constructor <;> linarith

lemma total_span :
    |budget s * (∑ j ∈ s.box (2*s.q), g.wt j) - budget s| ≤ 2*spare s := by
  have hm := g.mass
  simp only [Design.Noise.sum,mul_one] at hm
  have he := mul_le_mul (budget_le s) hm (abs_nonneg _) s.Mp.le
  rw [show ∀ x, budget s * x - budget s = budget s * (x-1) by intros;ring,
    abs_mul,abs_of_nonneg (budget_pos s)]
  apply he.trans_eq
  unfold spare
  ring

lemma used_range :
    s.M - 102*spare s ≤ used g ∧ (used g:ℝ) ≤ s.M - 74*spare s := by
  have hb := abs_le.mp (total_span g)
  have h₀ := Finset.sum_le_sum (s := s.box (2*s.q)) (fun j _ => (qty_lim g j).1)
  have h₁ := Finset.sum_le_sum (s := s.box (2*s.q)) (fun j _ => (qty_lim g j).2)
  rw [← Finset.mul_sum] at h₀
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h₁
  rw [used,Nat.cast_sum]
  have hc : ((s.box (2*s.q)).card:ℝ) ≤ 3*spare s :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith [s.q1] : 1 ≤ 2*s.q))).trans (cost_card s)
  unfold budget at *
  constructor <;> linarith

lemma spent_limit : spent g ≤ s.M := by
  have hq := s.qp
  have h₀ (j : ℤ) (hj : j ∈ s.box (2*s.q)) :
      (qty g j:ℝ)*(step s.h j)^2 ≤ budget s*(g.wt j*(step s.h j)^2)+8*(2*s.q)^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) ((s.box_iff _ _).mp hj) 2
    rw [sq_abs] at H
    linarith [mul_le_mul_of_nonneg_right (qty_lim g j).2 (sq_nonneg (step s.h j))]
  apply (Finset.sum_le_sum h₀).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left g.second (budget_pos s)
  unfold Design.Noise.sum at h₁
  have h₂ : budget s * (1+11/s.q) ≤ budget s + 11*spare s := by
    rw [mul_add,mul_one]
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_right (budget_le s) (by positivity : 0 ≤ 11/s.q)).trans_eq
    unfold spare
    ring
  have hc := cost_card s
  unfold budget at *
  linarith [Sp s]

end Gases.RingGas.Maxwell.Dyadic

