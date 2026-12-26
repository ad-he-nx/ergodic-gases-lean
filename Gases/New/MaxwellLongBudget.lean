module

public import Gases.New.MaxwellLongBins

@[expose] public section
/-! The integer velocity counts fit into the prescribed mass and energy.
The reserve is N/q and pays for all lattice rounding. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (g : Scale)

def budget := g.N - 100*spare g
def desired (j : ℤ) := budget g * wt g j / 8
def qty (j : ℤ) := 8*allot (desired g j)
def used := ∑ j ∈ cells g, qty g j
def spent := ∑ j ∈ cells g, (qty g j : ℝ)*(vel g j)^2

lemma budget_le : budget g ≤ g.N := by unfold budget; linarith [Sp g]

lemma reserve_small : 100000 * spare g ≤ g.N := by
  rw [spare,← mul_div_assoc,div_le_iff₀ (qp g),mul_comm]
  exact mul_le_mul_of_nonneg_left g.largeq (Np g).le

lemma budget_pos : 0 ≤ budget g := by
  unfold budget
  linarith [Sp g,reserve_small g]

lemma ds_pos (j : ℤ) : 0 ≤ desired g j :=
  div_nonneg (mul_nonneg (budget_pos g) (wtpos g _).le) (by norm_num)

lemma qty_lim (j : ℤ) :
    budget g * wt g j ≤ (qty g j:ℝ) ∧ (qty g j:ℝ) ≤ budget g * wt g j + 8 := by
  have H := allot_low (desired g j)
  have K := allot_hi _ (ds_pos g j)
  rw [qty,Nat.cast_mul,Nat.cast_ofNat]
  unfold desired at *
  constructor <;> linarith

lemma total_span :
    |budget g * (∑ j ∈ cells g, wt g j) - budget g| ≤ spare g := by
  have he := mul_le_mul (budget_le g) (profile_zero g) (abs_nonneg _) (Np g).le
  rw [show ∀ x, budget g * x - budget g = budget g * (x-1) by intros;ring,
    abs_mul,abs_of_nonneg (budget_pos g)]
  apply he.trans
  rw [mul_one_div,spare]
  exact div_le_div_of_nonneg_left (Np g).le (qp g)
    (le_mul_of_one_le_right (qp g).le (R1 g))

lemma cost_card : ((cells g).card:ℝ)*g.R^2 ≤ 3*spare g := by
  linarith [mul_le_mul_of_nonneg_right (cell_card g) (sq_nonneg g.R), reserve g]

lemma used_range :
    g.N - 101*spare g ≤ used g ∧ (used g:ℝ) ≤ g.N - 75*spare g := by
  have hb := abs_le.mp (total_span g)
  have h₀ := Finset.sum_le_sum (s := cells g) (fun j _ => (qty_lim g j).1)
  have h₁ := Finset.sum_le_sum (s := cells g) (fun j _ => (qty_lim g j).2)
  rw [← Finset.mul_sum] at h₀
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h₁
  rw [used,Nat.cast_sum]
  have hc : ((cells g).card:ℝ) ≤ 3*spare g :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (R1 g))).trans (cost_card g)
  unfold budget at *
  constructor <;> linarith

lemma spent_limit : spent g ≤ g.N := by
  have hh := Rp g
  have hq := qp g
  have h₀ (j : ℤ) (hj : j ∈ cells g) :
      (qty g j:ℝ)*(vel g j)^2 ≤ budget g*(wt g j*(vel g j)^2)+8*g.R^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) ((cell_iff g _).mp hj) 2
    rw [sq_abs] at H
    linarith [mul_le_mul_of_nonneg_right (qty_lim g j).2 (sq_nonneg (vel g j))]
  apply (Finset.sum_le_sum h₀).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (weighted_energy g) (budget_pos g)
  have h₂ : budget g * (1+10/(g.q*g.R)) ≤ budget g + 10*spare g := by
    rw [mul_add,mul_one]
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_right (budget_le g) (by positivity : 0 ≤ 10/(g.q*g.R))).trans
    unfold spare
    field_simp
    linarith [mul_le_mul_of_nonneg_left (R1 g) (Np g).le]
  unfold budget at *
  linarith [cost_card g,Sp g]

end Gases.RingGas.Maxwell.Long
