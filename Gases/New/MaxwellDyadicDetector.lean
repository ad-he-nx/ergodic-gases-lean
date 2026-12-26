module

public import Gases.New.MaxwellDyadicControl
public import Gases.New.MaxwellDyadicTranslated

@[expose] public section
/-! The averaged response retains the Gaussian cancellation, uniformly
in time. In particular no time multiplier appears on the first moment
of the added noise. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Design
variable (s : Design) (F : Probe) (t : ℝ) {a : ℝ}

lemma translated (ha : |a| ≤ 1) (ht : t ∈ Icc 0 s.T) (u : ℝ) :
    |s.base (response (displaced F t u) a t) +
      s.base (fun _ => 1)*origin F t u - target F| ≤
      138/s.q + 136/(1+t) + 2*|u| := by
  have hh := s.base_response (displaced F t u) t ha ht
  have he := displaced_bound F t u
  have hu : |(s.base (fun _ => 1)-1)*origin F t u| ≤ 8/s.q+|u| := by
    rw [abs_mul]
    apply (mul_le_mul s.mass (F.bound _ _) (abs_nonneg _)
      (by have := s.qp; positivity)).trans
    change 2/s.q*(4+|u|) ≤ _
    have hl := div_le_one_of_le₀ (by linarith [s.big] : 2 ≤ s.q) s.qp.le
    rw [mul_add]
    linarith [mul_le_of_le_one_left (abs_nonneg u) hl,show 8/s.q = 2/s.q*4 by ring]
  rw [_root_.abs_le] at hh he hu ⊢
  constructor <;> linarith [show 138/s.q = 130/s.q + 8/s.q by ring]

lemma paired (ha : |a| ≤ 1) (ht : t ∈ Icc 0 s.T) (u : ℝ) :
    |s.base (fun v => (response F a t (v+u)+response F a t (v-u))/2) - target F| ≤
      138/s.q + 136/(1+t) + 2*|u| := by
  have h₁ := s.translated F t ha ht u
  have h₂ := s.translated F t ha ht (-u)
  rw [abs_neg] at h₂
  have e := pair_le h₁ h₂
  rw [show (target F + target F)/2=target F by ring] at e
  apply le_trans _ e
  apply le_of_eq
  congr 2
  simp only [base,mul_one,response_shift,Finset.sum_div,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {s}
lemma Noise.response_estimate (D : s.Noise) (ha : |a| ≤ 1) (ht : t ∈ Icc 0 s.T) :
    |D.sum (response F a t) - target F| ≤ 2200/s.q + 136/(1+t) := by
  let c := 138/s.q + 136/(1+t)
  let f (i : ℤ) := s.base (fun v => (response F a t (v+step s.h i)+
    response F a t (v-step s.h i))/2)
  let g (i : ℤ) := |step s.h i|
  have h := D.K.abs_le (f := f - (fun _ => target F)) (g := (fun _ => c) + (2:ℝ) • g)
    (fun i _ => s.paired F t ha ht _)
  rw [map_sub,map_add,map_smul,D.K.const,D.K.const,smul_eq_mul] at h
  rw [D.pair]
  apply h.trans
  have hx : D.K.avg g ≤ 1025/s.q := D.first
  unfold c
  simp only [div_eq_mul_inv] at hx ⊢
  linarith [inv_pos.mpr s.qp]

end Design
end Gases.RingGas.Maxwell.Dyadic
