module

public import Gases.New.MaxwellLongAngular
public import Gases.New.MaxwellLongBudget

@[expose] public section
/-! Quadrature for the entire lattice at general precision. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (g : Scale) {ε : ℝ}

def rawGoal (ε : ℝ) (F : Probe) (t : ℝ) :=
  budget g*(∑ j ∈ cells g, wt g j * response F (tilt ε) t (vel g j))
def signal (ε t : ℝ) := budget g*(ε/2)*profile g t

lemma bin_block (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (j : ℤ) (hj : j ∈ cells g) :
    Block (qty g j) ((qty g j:ℝ)*vel g j^2)
      (fun t => budget g*(ε/2)*(wt g j*cos (t*vel g j)))
      (fun F t => budget g*(wt g j*response F (tilt ε) t (vel g j)))
      (400*g.R^2 + budget g*(wt g j*(1/g.q))) := by
  have H := angular_block g (tilt_le hε hε') (ds_pos g j)
    ((cell_iff g _).mp hj)
  convert! H using 1
  · rw [qty,Nat.cast_mul,Nat.cast_ofNat]
  · funext t
    unfold desired
    linear_combination -(budget g * wt g j * cos (t*vel g j)/2) * tilt_eq ε
  · funext F t; unfold desired; ring
  · unfold desired; ring

lemma mainBlock (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    Block (used g) (spent g) (signal g ε) (rawGoal g ε) (2000*spare g) := by
  have h := Block.sum (cells g) (bin_block g hε hε')
  simp only [← Finset.mul_sum] at h
  have he : (∑ j ∈ cells g, (400*g.R^2+budget g*(wt g j*(1/g.q)))) ≤ 2000*spare g := by
    have hh := qp g
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
      ← Finset.sum_mul,← mul_assoc (budget g)]
    have hi : budget g * (∑ j ∈ cells g, wt g j) ≤ g.N := by
      have hb := (abs_le.mp (total_span g)).2
      unfold budget at *
      linarith [Sp g]
    have h₀ := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1/g.q)
    rw [show g.N*(1/g.q)=spare g by unfold spare;field_simp] at h₀
    linarith [cost_card g,Sp g]
  exact h.weaken (H' := rawGoal g ε) (fun F t => by
    unfold rawGoal
    rw [sub_self,abs_zero,add_zero]
    exact he)

end Gases.RingGas.Maxwell.Long

