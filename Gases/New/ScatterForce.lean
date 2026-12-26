module

public import Gases.New.ScatterSolution

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 170000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

namespace Solution
variable {ν : Measure (Ticket n)} [IsProbabilityMeasure ν] (A B : Solution ν κ) {a b c w : ℝ}
lemma force_point (t : ℝ) (z : Ticket n) :
    A.daErr B t z ≤ 5*|κ| * (A.dxErr B t z + mean ν (A.dxErr B) t) := by
  let d := A.dxErr B t
  have hb : Integrable (fun y => 5*|κ| * (d z + d y)) ν :=
    ((integrable_const _).add ((A.goodX B).int t)).const_mul _
  unfold daErr acc
  rw [←integral_sub (A.xi t z) (B.xi t z),←Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hb (ae_of_all _ fun y => ?_)).trans
  · rw [integral_const_mul,integral_add (integrable_const _) ((A.goodX B).int t),
      integral_const,probReal_univ,one_smul]
    exact le_rfl
  · rw [Real.norm_eq_abs]
    exact (kern_lip κ _ _).trans (mul_le_mul_of_nonneg_left (dist_sub_bound _ _ _ _)
      (by positivity))

lemma force_mean (t : ℝ) :
    mean ν (A.daErr B) t ≤ 10*|κ| * mean ν (A.dxErr B) t := by
  have hi := (A.goodX B).int t
  have hh := integral_mono ((A.goodA B).int t) ((hi.add (integrable_const
    (mean ν (A.dxErr B) t))).const_mul (5*|κ|)) (A.force_point B t)
  unfold mean at *
  simp only [Pi.add_apply,integral_const_mul,integral_add hi (integrable_const _),
    integral_const,probReal_univ,one_smul] at hh
  exact hh.trans (le_of_eq (by ring))
lemma path_bound {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hc : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    |f b - f a| ≤ ∫ t in a..b, |g t| := by
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable a b)]
  exact intervalIntegral.abs_integral_le_integral_abs hab

omit [IsProbabilityMeasure ν] in
lemma x_change (z : Ticket n) (hab : a ≤ b) :
    |A.dxErr B b z - A.dxErr B a z| ≤ ∫ t in a..b, A.dvErr B t z := by
  have H := path_bound (f := fun t => A.lift t z - B.lift t z)
    (g := fun t => A.v t z - B.v t z) (fun t => (A.dx t z).sub (B.dx t z))
    ((A.cv.sub B.cv).comp (show Continuous (fun t : ℝ => (t,z)) by fun_prop)) hab
  apply le_trans _ H
  apply le_trans _ (short _)
  rw [AddCircle.coe_sub,AddCircle.coe_sub,AddCircle.coe_sub,A.coe,B.coe,A.coe,B.coe,
    dxErr,dxErr,dist_eq_norm,dist_eq_norm]
  exact abs_norm_sub_norm_le _ _

lemma continuous_slice {f : ℝ → Ticket n → ℝ} (hf : Continuous (Function.uncurry f))
    (z : Ticket n) : Continuous (fun t => f t z) :=
  hf.comp (show Continuous (fun t : ℝ => (t,z)) by fun_prop)

lemma v_change (z : Ticket n) (hab : a ≤ b) :
    |A.dvErr B b z - A.dvErr B a z| ≤ ∫ t in a..b, A.daErr B t z := by
  have H := path_bound (f := fun t => A.v t z - B.v t z)
    (g := fun t => A.acc t z - B.acc t z) (fun t => (A.dv t z).sub (B.dv t z))
    ((continuous_slice (f := A.acc) A.ca z).sub (continuous_slice (f := B.acc) B.ca z)) hab
  exact (abs_abs_sub_abs_le _ _).trans H

end Solution
end Gases.RingGas.Scattering

