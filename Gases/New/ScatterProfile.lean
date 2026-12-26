module

public import Gases.New.ScatterFixed

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

namespace Data
variable (h : Data κ ε)

def V (t : ℝ) (p : Particle) : ℝ := p.2 - exp (-t) * R (h.F h.d) (t,p)
def L (t : ℝ) (p : Particle) : ℝ := arg p.1 + t*p.2 + exp (-t)*h.d (t,p)
def profile (t : ℝ) (p : Particle) : Particle := (X h.d t p,h.V t p)
def initial : Measure Particle := (freeLaw ε 0).map (h.profile 0)

lemma lift_eq (t : ℝ) (p : Particle) : (h.L t p : Angle) = X h.d t p := by
  rw [L,AddCircle.coe_add,AddCircle.coe_add,arg_coe]
  rfl

lemma V_cont : Continuous fun z : ℝ × Particle => h.V z.1 z.2 := by
  unfold V
  fun_prop

lemma profile_cont : Continuous fun z : ℝ × Particle => h.profile z.1 z.2 :=
  (X_cont h.d).prodMk h.V_cont

lemma profile_space (t : ℝ) : Continuous (h.profile t) :=
  h.profile_cont.comp (continuous_const.prodMk continuous_id)

instance prob : IsProbabilityMeasure h.initial :=
  haveI := freeLaw_prob h.unit 0
  by unfold initial; infer_instance

lemma L_deriv (p : Particle) (t : ℝ) :
    HasDerivAt (fun s => h.L s p) (h.V t p) t := by
  have he := R_deriv (R (h.F h.d)) p t
  rw [h.eq] at he
  convert! ((((hasDerivAt_id' t).mul_const p.2).const_add (arg p.1)).add he) using 1
  unfold V
  ring

lemma V_deriv (p : Particle) (t : ℝ) :
    HasDerivAt (fun s => h.V s p)
      (field (freeLaw ε 0) κ (X h.d t) (X h.d t p)) t := by
  convert! (R_deriv (h.F h.d) p t).const_sub p.2 using 1
  change _ = - -(exp (-t) * (exp t * _))
  rw [neg_neg,←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul]

lemma V_bound (t : ℝ) (p : Particle) : |h.V t p - p.2| ≤ exp (-t)*(κ*ε) := by
  rw [V,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (((R (h.F h.d)).norm_coe_le_norm _).trans
    ((R_norm _).trans h.force_norm)) (exp_pos _).le

lemma V_size (t : ℝ) (p : Particle) : |h.V t p| ≤ |p.2| + exp (-t)*(κ*ε) := by
  linarith [(abs_sub_abs_le_abs_sub _ _).trans (h.V_bound t p)]

lemma profile_bound (t : ℝ) (p : Particle) :
    cost (h.profile t p) (shear t p) ≤ 2*(κ*ε)*exp (-t) := by
  have ha := X_bound h.d 0 t p
  rw [dist_zero_right,X_zero] at ha
  change dist (X h.d t p) (shear t p).1 + dist (h.V t p) p.2 ≤ _
  rw [Real.dist_eq]
  linarith [ha.trans (mul_le_mul_of_nonneg_left h.d_norm (exp_pos _).le),h.V_bound t p]

lemma V_int (t : ℝ) : Integrable (fun p => |h.V t p|) (freeLaw ε 0) := by
  haveI := freeLaw_prob h.unit 0
  have hc : Continuous (h.V t) := continuous_snd.comp (h.profile_space t)
  exact ((freeLaw_moment h.unit 0).add (integrable_const (exp (-t)*(κ*ε)))).mono'
    hc.abs.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs,abs_abs]; exact h.V_size _ _)

lemma moment : FirstMoment h.initial := by
  apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable
    (fun p : Particle => |p.2|) h.initial) (h.profile_space 0).measurable.aemeasurable).mpr
  exact h.V_int 0

end Data
end Gases.RingGas.Scattering

