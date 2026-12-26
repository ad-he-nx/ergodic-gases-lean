module

public import Gases.Models

public import Gases.DisintegrPair
public import Gases.FiberMaps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
/-! Lebesgue integral identities on a full turn of a periodic variable, and
normalization lemmas for measures obtained by projecting a finite cover. -/
noncomputable section
namespace Gases.Micro
open MeasureTheory Real Set Function Dynamics
open scoped ENNReal

lemma periodic_window {T : ℝ} (ht : 0 < T) {f : ℝ → ℝ≥0∞} (hf : Periodic f T) (a : ℝ) :
    (∫⁻ x in Ioo a (a+T), f x) = ∫⁻ x in Ico 0 T, f x := by
  haveI : VAddInvariantMeasure (AddSubgroup.zmultiples T) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := 0) (b := T) (μ := volume)),
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := 0) (b := T) (μ := volume))]
  have h := isAddFundamentalDomain_Ioc ht 0 volume
  rw [zero_add] at h
  exact (isAddFundamentalDomain_Ioc ht a volume).setLIntegral_eq h f hf.map_vadd_zmultiples

lemma periodic_translate {T : ℝ} (ht : 0 < T) {f : ℝ → ℝ≥0∞} (hf : Periodic f T) (a : ℝ) :
    (∫⁻ x in Ico 0 T, f (a+x)) = ∫⁻ x in Ico 0 T, f x := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico,
    (measurePreserving_add_left volume a).setLIntegral_comp_emb
      (MeasurableEquiv.addLeft a).measurableEmbedding f,
    image_const_add_Ioo,add_zero,periodic_window ht hf,Measure.restrict_congr_set Ioo_ae_eq_Ico]

lemma angle_reflect {f : ℝ → ℝ≥0∞} (hf : Periodic f (2*π)) (a : ℝ) :
    (∫⁻ θ, f (a-θ) ∂angle) = ∫⁻ θ, f θ ∂angle := by
  rw [angle,← Measure.restrict_congr_set Ioo_ae_eq_Ico,
    (volume.measurePreserving_sub_left a).setLIntegral_comp_emb
      (MeasurableEquiv.subLeft a).measurableEmbedding f,
    image_const_sub_Ioo,sub_zero]
  simpa only [sub_add_cancel,Measure.restrict_congr_set
      (Ioo_ae_eq_Ico (a := 0) (b := 2*π) (μ := volume))] using
    periodic_window (by positivity : 0 < 2*π) hf (a-2*π)

instance wallAxis_finite : IsFiniteMeasure wallAxis :=
  isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

lemma mirror_integral {g : ℝ → ℝ≥0∞} (h : ∀ x, g (2*π-x) = g x) :
    (∫⁻ x, g x ∂angle) = 2 * ∫⁻ x, g x ∂wallAxis := by
  have hm : (∫⁻ x in Ioo 0 π, g x) = ∫⁻ x in Ioo π (2*π), g x := by
    calc
      _ = ∫⁻ x in Ioo 0 π, g (2*π-x) := by simp only [h]
      _ = _ := by
        rw [(volume.measurePreserving_sub_left (2*π)).setLIntegral_comp_emb
          (MeasurableEquiv.subLeft (2*π)).measurableEmbedding g,
          image_const_sub_Ioo,sub_zero,show 2*π-π = π by ring]
  rw [angle,wallAxis,← Ico_union_Ico_eq_Ico pi_pos.le (by linarith [pi_pos] : π ≤ 2*π),
    lintegral_union measurableSet_Ico (Ico_disjoint_Ico.mpr
      ((min_le_left _ _).trans (le_max_right _ _))),two_mul (∫⁻ x in Ioo 0 π, g x),
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := 0) (b := π) (μ := volume)),
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := π) (b := 2*π) (μ := volume)),hm]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
lemma normalize_map (μ : Measure X) {f : X → Y} (hf : Measurable f) :
    (Dynamics.normalize μ).map f = Dynamics.normalize (μ.map f) := by
  rw [Dynamics.normalize,Dynamics.normalize,Measure.map_smul,Measure.map_apply hf MeasurableSet.univ,preimage_univ]
  exact hf.aemeasurable

lemma normalize_smul (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) :
    Dynamics.normalize (c • μ) = Dynamics.normalize μ := by
  rw [Dynamics.normalize,Dynamics.normalize,Measure.smul_apply,smul_eq_mul,smul_smul,
    ENNReal.mul_inv (Or.inl hc) (Or.inl hc'),mul_right_comm,
    ENNReal.inv_mul_cancel hc hc',one_mul]

lemma normalize_coeff (μ : Measure X) {c : ℝ} (hc : 0 < c) :
    Dynamics.normalize (coeff c • μ) = Dynamics.normalize μ :=
  normalize_smul μ (by unfold coeff; positivity) ENNReal.ofReal_ne_top

end Gases.Micro
