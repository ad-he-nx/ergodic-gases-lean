module

public import Gases.New.ScatterLine

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

def freeze (f : Line) : Line :=
  .ofNormedAddCommGroup (fun z => R f (τ z,()))
    ((R f).continuous.comp (τ_cont.prodMk continuous_const)) ‖f‖
    (fun z => ((R f).norm_coe_le_norm (τ z,())).trans (R_norm f))

lemma freeze_eq (f : Line) (z : ℝ × Unit) :
    freeze f z = ∫ s in Ioi (0:ℝ), exp (-s)*f (τ z+s,()) := rfl

lemma freeze_norm (f : Line) : ‖freeze f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun z =>
    ((R f).norm_coe_le_norm (τ z,())).trans (R_norm f)

def A₀ : Line →ₗ[ℝ] Line where
  toFun := freeze
  map_add' f g := by
    ext z
    simp only [BoundedContinuousFunction.add_apply,freeze_eq,mul_add]
    exact integral_add (tail_int f (τ z,())) (tail_int g (τ z,()))
  map_smul' c f := by
    ext z
    simp only [RingHom.id_apply,BoundedContinuousFunction.smul_apply,freeze_eq,smul_eq_mul]
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring

def A : Line →L[ℝ] Line := A₀.mkContinuous 1 fun f => by
  rw [one_mul]; exact freeze_norm f

lemma A_dist (f g : Line) : dist (A f) (A g) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact freeze_norm _
def rescale (f : Corr) (p : Particle) : Line :=
  .ofNormedAddCommGroup (fun z => exp (-τ z) * f (2*τ z,p))
    (by fun_prop) ‖f‖ (fun z => by
      rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (τ_nonneg z)))).trans (f.norm_coe_le_norm _))

lemma rescale_eq (f : Corr) (p : Particle) (z : ℝ × Unit) :
    rescale f p z = exp (-τ z) * f (2*τ z,p) := rfl

lemma A_rescale (f : Corr) (p : Particle) : (2:ℝ) • A (rescale f p) = rescale (R f) p := by
  ext z
  change 2*freeze (rescale f p) z = _
  rw [freeze_eq,rescale_eq]
  let g (s : ℝ) := exp (-s)*f (2*τ z+s,p)
  have he := integral_comp_mul_left_Ioi g 0 (show (0:ℝ)<2 by norm_num)
  rw [mul_zero,smul_eq_mul] at he
  have hh : (∫ s in Ioi (0:ℝ), exp (-s)*rescale f p (τ z+s,())) =
      exp (-τ z) * ∫ s in Ioi (0:ℝ), g (2*s) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [rescale_eq,show τ (τ z+x,()) = τ z+x from max_eq_right
      (add_nonneg (τ_nonneg z) (le_of_lt hx))]
    unfold g
    rw [←mul_assoc,←exp_add,←mul_assoc,←exp_add,show -x + -(τ z+x) =
      -τ z + -(2*x) by ring,mul_add]
  rw [hh,he]
  change 2*(exp (-τ z)*(2⁻¹ * R f (2*τ z,p))) = _
  ring
end Gases.RingGas.Scattering

