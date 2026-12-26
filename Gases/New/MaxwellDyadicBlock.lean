module

public import Gases.New.MaxwellDyadicBudget

@[expose] public section
/-! Quadrature for the entire lattice at general precision. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {s : Design} (g : s.Noise) {ε : ℝ}

def rawGoal (ε : ℝ) (F : Probe) (t : ℝ) :=
  budget s*(∑ j ∈ s.box (2*s.q), g.wt j * response F (tilt ε) t (step s.h j))
def shape (t : ℝ) := g.sum (fun v => cos (t*v))
lemma shape_small {t : ℝ} (ht : t ∈ Icc 0 s.T) : |shape g t| ≤ 3*exp (-t) := g.decay ht

def signal (ε t : ℝ) := budget s*(ε/2)*shape g t

lemma bin_block (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (j : ℤ) (hj : j ∈ s.box (2*s.q)) :
    Block (qty g j) ((qty g j:ℝ)*step s.h j^2)
      (fun t => budget s*(ε/2)*(g.wt j*cos (t*step s.h j)))
      (fun F t => budget s*(g.wt j*response F (tilt ε) t (step s.h j)))
      (400*(2*s.q)^2 + budget s*(g.wt j*(1/s.q))) := by
  have H := Long.angular_block s.angular (tilt_le hε hε') (ds_pos g j)
    ((s.box_iff _ _).mp hj)
  convert! H using 1
  · rw [qty,Nat.cast_mul,Nat.cast_ofNat]
  · funext t
    unfold desired
    linear_combination -(budget s * g.wt j * cos (t*step s.h j)/2) * tilt_eq ε
  · funext F t; unfold desired; ring
  · unfold desired; simp only [Design.angular]; ring

lemma mainBlock (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    Block (used g) (spent g) (signal g ε) (rawGoal g ε) (2000*spare s) := by
  have h := Block.sum (s.box (2*s.q)) (bin_block g hε hε')
  simp only [← Finset.mul_sum] at h
  have he : (∑ j ∈ s.box (2*s.q), (400*(2*s.q)^2+budget s*(g.wt j*(1/s.q)))) ≤ 2000*spare s := by
    have hh := s.qp
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
      ← Finset.sum_mul,← mul_assoc (budget s)]
    have hi : budget s * (∑ j ∈ s.box (2*s.q), g.wt j) ≤ s.M := by
      have hb := (abs_le.mp (total_span g)).2
      unfold budget at *
      linarith [Sp s]
    have h₀ := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1/s.q)
    rw [show s.M*(1/s.q)=spare s by unfold spare;field_simp] at h₀
    linarith [cost_card s,Sp s]
  exact h.weaken (H' := rawGoal g ε) (fun F t => by
    unfold rawGoal
    rw [sub_self,abs_zero,add_zero]
    exact he)

end Gases.RingGas.Maxwell.Dyadic



