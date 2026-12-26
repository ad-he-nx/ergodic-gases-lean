module

public import Gases.New.MaxwellBudget

@[expose] public section
/-! Quadrature of the whole velocity lattice with integer populations. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε : ℝ}

def tilt (ε : ℝ) := ε/cos (π/4)
lemma tilt_eq (ε : ℝ) : tilt ε * cos (π/4) = ε :=
  div_mul_cancel₀ _ (by rw [Real.cos_pi_div_four]; positivity)
lemma tilt_le (hε : 0 < ε) (hε' : ε ≤ 1/2) : |tilt ε| ≤ 1 := by
  rw [tilt,Real.cos_pi_div_four,abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ (by linarith [Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2)])
    (by positivity)

def rawGoal (r ε : ℝ) (F : Probe) (t : ℝ) :=
  budget r*(∑ j ∈ cells r, wt r j * response F (tilt ε) t (vel r j))
def signal (r ε t : ℝ) := budget r*(ε/2)*profile r t

lemma bin_block (hr : 100000 ≤ r) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (j : ℤ) (hj : j ∈ cells r) :
    Block (qty r j) ((qty r j:ℝ)*vel r j^2)
      (fun t => budget r*(ε/2)*(wt r j*cos (t*vel r j)))
      (fun F t => budget r*(wt r j*response F (tilt ε) t (vel r j)))
      (400*r^3 + budget r*(wt r j*(1/r))) := by
  have H := angular_block (above hr) (tilt_le hε hε') (ds_pos hr j)
    ((cell_iff (above hr) _).mp hj)
  convert! H using 1
  · rw [qty,Nat.cast_mul,Nat.cast_ofNat]
  · funext t
    unfold desired
    linear_combination -(budget r * wt r j * cos (t*vel r j)/2) * tilt_eq ε
  · funext F t; unfold desired; ring
  · unfold desired; ring

lemma mainBlock (hr : 100000 ≤ r) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    Block (used r) (spent r) (signal r ε) (rawGoal r ε) (2*r^11) := by
  have h := Block.sum (cells r) (bin_block hr hε hε')
  simp only [← Finset.mul_sum] at h
  have he : (∑ j ∈ cells r, (400*r^3+budget r*(wt r j*(1/r)))) ≤ 2*r^11 := by
    have hh : 0 < r := by linarith
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
      ← Finset.sum_mul,← mul_assoc (budget r)]
    have hi : budget r * (∑ j ∈ cells r, wt r j) ≤ r^12 := by
      have hb := (abs_le.mp (total_span hr)).2
      unfold budget at *
      linarith [show 0 ≤ r^11 by positivity]
    have h₀ := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1/r)
    rw [show r^12*(1/r)=r^11 by field_simp] at h₀
    linarith [mul_le_mul_of_nonneg_right (cell_card (above hr)) (by positivity : 0 ≤ 400*r^3),
      mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ r^10),show 0 ≤ r^10 by positivity]
  exact h.weaken (H' := rawGoal r ε) (fun F t => by
    unfold rawGoal
    rw [sub_self,abs_zero,add_zero]
    exact he)

end Gases.RingGas.Maxwell
