module

public import Gases.New.MaxwellBalance

@[expose] public section
/-! The missing fraction of mass leaves room for integer rounding and
for the exact kinetic energy correction. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r : ℝ} {j : ℤ}

def budget (r : ℝ) := r^12 - 100*r^11
def desired (r : ℝ) (j : ℤ) := budget r * wt r j / 8
def qty (r : ℝ) (j : ℤ) := 8*allot (desired r j)
def used (r : ℝ) := ∑ j ∈ cells r, qty r j
def spent (r : ℝ) := ∑ j ∈ cells r, (qty r j : ℝ)*(vel r j)^2

lemma budget_le (hr : 10 ≤ r) : budget r ≤ r^12 := by
  unfold budget; have : 0 < r := by linarith
  exact sub_le_self _ (by positivity)

lemma above (hr : 100000 ≤ r) : 10 ≤ r := by linarith
lemma budget_pos (hr : 100000 ≤ r) : 0 ≤ budget r := by
  unfold budget
  have hh : 0 < r := by linarith
  rw [show r^12 = r*r^11 by ring]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma ds_pos (hr : 100000 ≤ r) (j : ℤ) : 0 ≤ desired r j :=
  div_nonneg (mul_nonneg (budget_pos hr) (wtpos (above hr) _).le) (by norm_num)

lemma qty_lim (hr : 100000 ≤ r) (j : ℤ) :
    budget r * wt r j ≤ (qty r j:ℝ) ∧ (qty r j:ℝ) ≤ budget r * wt r j + 8 := by
  have H := allot_low (desired r j)
  have K := allot_hi _ (ds_pos hr j)
  rw [qty,Nat.cast_mul,Nat.cast_ofNat]
  unfold desired at *
  constructor <;> linarith

lemma total_span (hr : 100000 ≤ r) :
    |budget r * (∑ j ∈ cells r, wt r j) - budget r| ≤ r^11 := by
  have hh : 0 < r := by linarith
  have he := mul_le_mul (budget_le (above hr)) (profile_zero (above hr))
    (abs_nonneg _) (by positivity)
  rw [show ∀ x, budget r * x - budget r = budget r * (x-1) by intros;ring,
    abs_mul,abs_of_nonneg (budget_pos hr)]
  apply he.trans
  rw [show r^12*(1/r^3) = r^9 by field_simp]
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma used_range (hr : 100000 ≤ r) :
    r^12 - 101*r^11 ≤ used r ∧ (used r:ℝ) ≤ r^12 - 75*r^11 := by
  have hb := abs_le.mp (total_span hr)
  have h₀ := Finset.sum_le_sum (s := cells r) (fun j _ => (qty_lim hr j).1)
  have h₁ := Finset.sum_le_sum (s := cells r) (fun j _ => (qty_lim hr j).2)
  rw [← Finset.mul_sum] at h₀
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h₁
  rw [used,Nat.cast_sum]
  unfold budget at *
  constructor <;> linarith [cell_card (above hr),pow_le_pow_right₀ (show 1 ≤ r by linarith)
    (by decide : 7 ≤ 11)]

lemma spent_limit (hr : 100000 ≤ r) : spent r ≤ r^12 := by
  have hh : 0 < r := by linarith
  have h₀ (j : ℤ) (hj : j ∈ cells r) :
      (qty r j:ℝ)*(vel r j)^2 ≤ budget r*(wt r j*(vel r j)^2)+8*r^4 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) ((cell_iff (above hr) j).mp hj) 2
    rw [sq_abs] at H
    linarith [mul_le_mul_of_nonneg_right (qty_lim hr j).2 (sq_nonneg (vel r j))]
  apply (Finset.sum_le_sum h₀).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (weighted_energy (above hr)) (budget_pos hr)
  have h₂ : budget r * (1+10/r^3) ≤ budget r + 10*r^9 := by
    rw [mul_add,mul_one]
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_right (budget_le (above hr)) (by positivity : 0 ≤ 10/r^3)).trans_eq
    field_simp
  have h₃ := mul_le_mul_of_nonneg_right (cell_card (above hr)) (show 0 ≤ 8*r^4 by positivity)
  unfold budget at *
  linarith [pow_le_pow_right₀ (show 1 ≤ r by linarith) (by decide : 9 ≤ 11),
    show 0 ≤ r^11 by positivity]

end Gases.RingGas.Maxwell
