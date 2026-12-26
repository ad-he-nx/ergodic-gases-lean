module

public import Gases.New.MaxwellGauss
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section
/-! A cone in the zero-momentum subspace has the same relative measure
in any centered ball. Slicing by the mean and then by density levels
gives the centered Gaussian direction law with no Jacobian constant left. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Pointwise
variable {n : ℕ} {C : Set (Hyper n)}

def Conical (C : Set (Hyper n)) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ v, r • v ∈ C ↔ v ∈ C

lemma cone_ball (hc : Conical C) (r : ℝ) :
    volume (ball 0 r ∩ C) = volume (ball (0 : Hyper n) r) * diskLaw n C := by
  by_cases hr : 0 < r
  · have hb : (fun v : Hyper n => r⁻¹ • v) ⁻¹' ball 0 1 = ball 0 r := by
      ext v
      simp only [mem_preimage,mem_ball,dist_zero_right,norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_lt_iff₀ hr,mul_one]
    have he : ball 0 r ∩ C = r • (ball 0 1 ∩ C) := by
      rw [←preimage_smul_inv₀ hr.ne',preimage_inter,hb]
      exact congrArg (ball 0 r ∩ ·) (Set.ext fun v => (hc _ (inv_pos.mpr hr) v).symm)
    have he' : ball (0 : Hyper n) r = r • ball (0 : Hyper n) 1 :=
      hb.symm.trans (preimage_smul_inv₀ hr.ne' _)
    rw [he,he',Measure.addHaar_smul_of_nonneg volume hr.le,
      Measure.addHaar_smul_of_nonneg volume hr.le,diskLaw,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply' isOpen_ball.measurableSet,inter_comm C,mul_assoc,
      ←mul_assoc (volume _),ENNReal.mul_inv_cancel (measure_ball_pos _ _ one_pos).ne'
        measure_ball_lt_top.ne,one_mul]
  · simp [ball_eq_empty.mpr (le_of_not_gt hr)]

def ell (n : ℕ) (s : ℝ) : Set (ℝ × Hyper n) :=
  {z | ‖z.2‖^2 + n*z.1^2 < s}

lemma ell_meas (n : ℕ) (s : ℝ) : MeasurableSet (ell n s) := by
  apply measurableSet_lt _ measurable_const
  fun_prop

lemma ell_section (s t : ℝ) :
    Prod.mk t ⁻¹' ell n s = ball (0 : Hyper n) √(s-n*t^2) := by
  ext v
  simp only [mem_preimage,ell,mem_setOf_eq,mem_ball,dist_zero_right,lt_sqrt (norm_nonneg _)]
  constructor <;> intro h <;> linarith

lemma cone_ell (hc : Conical C) (hm : MeasurableSet C) (s : ℝ) :
    volume (ell n s ∩ Prod.snd ⁻¹' C) = volume (ell n s) * diskLaw n C := by
  rw [Measure.volume_eq_prod,Measure.prod_apply ((ell_meas n s).inter (measurable_snd hm)),
    Measure.prod_apply (ell_meas n s),←lintegral_mul_const' (diskLaw n C) _ (measure_ne_top _ _)]
  apply lintegral_congr
  intro t
  rw [preimage_inter,ell_section]
  exact cone_ball hc _

variable [NeZero n]

lemma cone_pre (hc : Conical C) (hm : MeasurableSet C) (s : ℝ) :
    volume ((split n) ⁻¹' ell n s ∩ center ⁻¹' C) =
      volume ((split n) ⁻¹' ell n s) * diskLaw n C := by
  have he : (split n) ⁻¹' ell n s ∩ center ⁻¹' C =
      (split n) ⁻¹' (ell n s ∩ Prod.snd ⁻¹' C) := rfl
  haveI : (volume : Measure (ℝ × Hyper n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have ha := Measure.isAddLeftInvariant_eq_smul
    ((volume : Measure (Vec n)).map (split n)) volume
  rw [he,←Measure.map_apply (split n).continuous.measurable
      ((ell_meas n s).inter (measurable_snd hm)),
    ←Measure.map_apply (split n).continuous.measurable (ell_meas n s),
    ha,Measure.smul_apply,Measure.smul_apply,cone_ell hc hm,ENNReal.smul_def,
    ENNReal.smul_def,smul_eq_mul,smul_eq_mul,←mul_assoc]

lemma pdf_section {t : ℝ} (ht : 0 < t) :
    ∃ s, {g : Vec n | t < pdf g} = (split n) ⁻¹' ell n s := by
  let c := (√(2*π))⁻¹ ^ n
  have hc : 0 < c := by unfold c; positivity
  refine ⟨-2 * log (t/c),?_⟩
  ext g
  have e : ∑ i, (g i)^2 = ‖center g‖^2 + n*(avg g)^2 := by
    have h : merge (avg g,center g) = g := (split n).symm_apply_apply _
    exact (congrArg (fun x : Vec n => ∑ i, (x i)^2) h.symm).trans (merge_sq _)
  rw [mem_setOf_eq,pdf_eq,e]
  change t < c * _ ↔ ‖center g‖^2 + n*(avg g)^2 < _
  rw [←div_lt_iff₀' hc,←Real.log_lt_iff_lt_exp (by positivity)]
  constructor <;> intro h <;> linarith

/-- Centering independent normals and discarding their common radial
factor gives the direction of a uniform sample from the unit ball. -/
theorem center_cone (hc : Conical C) (hm : MeasurableSet C) :
    normals n (center ⁻¹' C) = diskLaw n C := by
  have h (S : Set (Vec n)) :
      normals n S = ∫⁻ t in Ioi (0:ℝ), (volume.restrict S) {g : Vec n | t < pdf g} := by
    rw [normals_eq,withDensity_apply']
    exact lintegral_eq_lintegral_meas_lt _ (ae_of_all _ pdf_nonneg) pdf_meas.aemeasurable
  calc
    _ = normals n univ * diskLaw n C := by
      rw [h,h,Measure.restrict_univ,←lintegral_mul_const' (diskLaw n C) _ (measure_ne_top _ _)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      obtain ⟨s,hs⟩ := pdf_section (n := n) ht
      rw [hs,Measure.restrict_apply' (center_cont.measurable hm),cone_pre hc hm]
    _ = _ := by rw [measure_univ,one_mul]

end Gases.RingGas.Maxwell
