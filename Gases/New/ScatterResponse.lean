module

public import Gases.New.ScatterField

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

abbrev Corr := Space Particle

def X (d : Corr) (t : ℝ) (p : Particle) : Angle :=
  (shear t p).1 + ((exp (-t) * d (t,p) : ℝ) : Angle)

lemma X_cont (d : Corr) : Continuous fun z : ℝ × Particle => X d z.1 z.2 := by
  have hc : Continuous (fun x : ℝ => (x:Angle)) := QuotientAddGroup.continuous_mk
  unfold X shear
  exact ((continuous_fst.comp continuous_snd).add
    (hc.comp (continuous_fst.mul (continuous_snd.comp continuous_snd)))).add
    (hc.comp (continuous_fst.neg.rexp.mul d.continuous))

lemma X_space (d : Corr) (t : ℝ) : Continuous (X d t) :=
  (X_cont d).comp (continuous_const.prodMk continuous_id)

lemma X_time (d : Corr) (p : Particle) : Continuous (fun t => X d t p) :=
  (X_cont d).comp (continuous_id.prodMk continuous_const)

lemma X_bound (d e : Corr) (t : ℝ) (p : Particle) :
    dist (X d t p) (X e t p) ≤ exp (-t) * dist d e := by
  rw [X,X,dist_add_left,dist_eq_norm,←AddCircle.coe_sub,←mul_sub]
  apply (short _).trans
  rw [abs_mul,abs_of_pos (exp_pos _),← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _) (exp_pos _).le

lemma X_zero (t : ℝ) : X 0 t = fun p => (shear t p).1 := by
  ext p
  simp [X]

def response (μ : Measure Particle) (κ : ℝ) (d : Corr) (z : ℝ × Particle) :=
  exp z.1 * field μ κ (X d z.1) (X d z.1 z.2)

lemma response_cont [IsProbabilityMeasure μ] (κ : ℝ) (d : Corr) :
    Continuous (response μ κ d) := by
  exact continuous_fst.rexp.mul (field_cont (X := fun z : ℝ × Particle => X d z.1)
    κ (fun z => X_space d z.1) (fun p => (X_time d p).comp continuous_fst) (X_cont d))

lemma response_lip [IsProbabilityMeasure μ] (hk : Small κ) (d e : Corr) (z : ℝ × Particle) :
    |response μ κ d z - response μ κ e z| ≤ (1/10) * dist d e := by
  unfold response
  rw [←mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (field_lip κ (X_space d z.1) (X_space e z.1)
    (X_bound d e z.1) (X_bound d e z.1 z.2)) (exp_pos z.1).le).trans
  rw [abs_of_pos hk.1,show exp z.1 * (10*κ*(exp (-z.1) * dist d e)) =
    10*κ*dist d e by rw [exp_neg]; field_simp]
  exact mul_le_mul_of_nonneg_right (by linarith [hk.2]) dist_nonneg

end Gases.RingGas.Scattering

