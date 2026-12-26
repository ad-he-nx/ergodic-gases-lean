module

public import Gases.Models

public import Gases.New.RingShell
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
/-! Independent standard normal velocities, the Maxwellian prediction, and
the splitting into center and zero-momentum coordinates. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology
variable {n : ℕ}

def normals (n : ℕ) := Measure.pi (fun _ : Fin n => normal)
def product (n : ℕ) := (uniform n).prod (normals n)

instance : IsProbabilityMeasure equilibrium := by unfold equilibrium; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (normals n) := by unfold normals; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (product n) := by unfold product; infer_instance

lemma rearrange (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow Angle ℝ (Fin n))
      (Measure.pi (fun _ : Fin n => equilibrium)) (product n) :=
  measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => angular) (fun _ => normal)

lemma normal_mean : (∫ x, x ∂normal) = 0 := integral_id_gaussianReal

lemma normal_second : (∫ x, x^2 ∂normal) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,integral_id_gaussianReal] at h
  simpa using! h

lemma normal_sq_integrable : Integrable (fun x : ℝ => x^2) normal :=
  (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq

def pdf (g : Vec n) := ∏ i, gaussianPDFReal 0 1 (g i)

lemma pdf_nonneg (g : Vec n) : 0 ≤ pdf g :=
  Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)

lemma pdf_meas : Measurable (pdf (n := n)) :=
  Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)

lemma pdf_eq (g : Vec n) :
    pdf g = (√(2*π))⁻¹ ^ n * Real.exp (-(∑ i, (g i)^2)/2) := by
  simp only [pdf,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.exp_sum,←Finset.sum_div,Finset.sum_neg_distrib]

lemma normals_eq (n : ℕ) :
    normals n = volume.withDensity (fun g : Vec n => ENNReal.ofReal (pdf g)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),volume_pi,Measure.restrict_pi_pi]
  have hi : Integrable (pdf (n := n)) (Measure.pi fun i => volume.restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1)
      (fun i => (integrable_gaussianPDFReal _ _).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ pdf_nonneg)]
  unfold pdf
  rw [
    integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

def second (g : Vec n) := avg (fun i => g i ^ 2)
lemma avg_cont : Continuous (avg (n := n)) := by unfold avg; fun_prop
lemma second_cont : Continuous (second (n := n)) := by unfold second avg; fun_prop

variable [NeZero n]

lemma size_pos (n : ℕ) [NeZero n] : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)

lemma avg_spec (g : Vec n) : n * avg g = ∑ i, g i := by
  rw [avg,mul_div_cancel₀ _ (size_pos n).ne']

def center (g : Vec n) : Hyper n :=
  ⟨WithLp.toLp 2 (fun i => g i - avg g),by
    change (∑ i, (g i-avg g)) = 0
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      avg_spec,sub_self]⟩

@[simp] lemma center_apply (g : Vec n) (i : Fin n) : (center g).val i = g i - avg g := rfl

def merge (z : ℝ × Hyper n) : Vec n := fun i => z.2.val i + z.1

lemma avg_merge (z : ℝ × Hyper n) : avg (merge z) = z.1 := by
  apply mul_left_cancel₀ (size_pos n).ne'
  rw [avg_spec]
  unfold merge
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,show ∑ i, z.2.val i = 0 from z.2.property,zero_add]

def splitLinear (n : ℕ) [NeZero n] : (ℝ × Hyper n) ≃ₗ[ℝ] Vec n where
  toFun := merge
  invFun g := (avg g,center g)
  left_inv z := by
    refine Prod.ext (avg_merge _) ?_
    apply Subtype.ext
    ext i
    change merge z i - avg (merge z) = z.2.val i
    rw [avg_merge,merge,add_sub_cancel_right]
  right_inv g := by funext i; exact sub_add_cancel _ _
  map_add' x y := by funext i; simp [merge]; ring
  map_smul' c x := by funext i; simp [merge,mul_add]

def split (n : ℕ) [NeZero n] : Vec n ≃L[ℝ] (ℝ × Hyper n) :=
  (splitLinear n).symm.toContinuousLinearEquiv

lemma center_cont : Continuous (center (n := n)) :=
  continuous_snd.comp (split n).continuous

omit [NeZero n] in
lemma merge_sq (z : ℝ × Hyper n) :
    ∑ i, (merge z i)^2 = ‖z.2‖^2 + n*z.1^2 := by
  simp only [merge,add_sq,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    show ∑ i, z.2.val i = 0 from z.2.property,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_zero,zero_mul,add_zero,hyper_sq]

lemma center_sq (g : Vec n) :
    ‖center g‖ ^ 2 = n*(second g-avg g^2) := by
  have h : merge (avg g, center g) = g := (split n).symm_apply_apply _
  have e := merge_sq (avg g,center g)
  rw [h] at e
  rw [mul_sub,second,avg_spec]
  exact (eq_sub_of_add_eq e.symm)

end Gases.RingGas.Maxwell
