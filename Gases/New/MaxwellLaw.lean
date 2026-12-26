module

public import Gases.New.MaxwellPowerResult

@[expose] public section
/-! The free angularly modulated Maxwellian and its exact velocity marginal. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {ε : ℝ}

def shear (T : ℝ) (p : Particle) : Particle := (p.1 + ((T*p.2:ℝ):Angle),p.2)
def shifted (ε T : ℝ) (p : Particle) := density ε (p.1 - ((T*p.2:ℝ):Angle))
def freeLaw (ε T : ℝ) : Measure Particle :=
  equilibrium.withDensity fun p => ENNReal.ofReal (shifted ε T p)

lemma shear_cont (T : ℝ) : Continuous (shear T) := by
  have hc : Continuous (fun x : ℝ => (x:Angle)) := QuotientAddGroup.continuous_mk
  exact (continuous_fst.add (hc.comp (continuous_const.mul continuous_snd))).prodMk continuous_snd

lemma shifted_cont (ε T : ℝ) : Continuous (shifted ε T) := by
  have hc : Continuous (fun x : ℝ => (x:Angle)) := QuotientAddGroup.continuous_mk
  exact (density_cont ε).comp (continuous_fst.sub (hc.comp (continuous_const.mul continuous_snd)))
lemma shifted_pos (he : |ε| ≤ 1) (T : ℝ) (p : Particle) : 0 ≤ shifted ε T p :=
  density_pos he _

lemma shear_law (T : ℝ) : MeasurePreserving (shear T) equilibrium equilibrium := by
  refine ⟨(shear_cont T).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (shear_cont T).measurable hs,equilibrium,
    Measure.prod_apply_symm ((shear_cont T).measurable hs),Measure.prod_apply_symm hs]
  apply lintegral_congr
  intro v
  exact measure_preimage_add_right angular ((T*v:ℝ):Angle) ((fun x : Angle => (x,v)) ⁻¹' s)

lemma freeLaw_shift (ε T : ℝ) : freeLaw ε T = (freeLaw ε 0).map (shear T) := by
  ext s hs
  rw [Measure.map_apply (shear_cont T).measurable hs,freeLaw,freeLaw,
    withDensity_apply _ hs,withDensity_apply _ ((shear_cont T).measurable hs),
    ← lintegral_indicator hs,← lintegral_indicator ((shear_cont T).measurable hs)]
  let f := s.indicator (fun p => ENNReal.ofReal (shifted ε T p))
  have hm : Measurable f := ((shifted_cont ε T).measurable.ennreal_ofReal).indicator hs
  have h := lintegral_map hm (shear_cont T).measurable (μ := equilibrium)
  rw [(shear_law T).map_eq] at h
  refine h.trans (lintegral_congr ?_)
  intro p
  by_cases hp : shear T p ∈ s
  · rw [show f (shear T p) = _ from indicator_of_mem hp _,indicator_of_mem (show p ∈ shear T ⁻¹' s from hp)]
    simp [shifted,shear]
  · exact (indicator_of_notMem hp _).trans (indicator_of_notMem (show p ∉ shear T ⁻¹' s from hp) _).symm

lemma freeLaw_integral (he : |ε| ≤ 1) (T : ℝ) (f : Particle → ℝ) :
    (∫ p, f p ∂freeLaw ε T) = ∫ p, shifted ε T p * f p ∂equilibrium := by
  rw [freeLaw, integral_withDensity_eq_integral_toReal_smul
    (shifted_cont ε T).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (shifted_pos he T _)]

lemma freeLaw_le (he : |ε| ≤ 1) (T : ℝ) : freeLaw ε T ≤ (2:ℝ≥0∞) • equilibrium := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [freeLaw,withDensity_apply _ hs,Measure.smul_apply,smul_eq_mul]
  have h : ∀ p : Particle, ENNReal.ofReal (shifted ε T p) ≤ 2 := by
    intro p
    have hu (x : Angle) : density ε x ≤ 2 := by
      have hh := (mul_le_of_le_one_left (abs_nonneg (cosine x)) he).trans (cosine_le x)
      rw [← abs_mul] at hh
      unfold density; linarith [(abs_le.mp hh).2]
    simpa using! ENNReal.ofReal_le_ofReal (show shifted ε T p ≤ 2 from hu _)
  apply (lintegral_mono (μ := equilibrium.restrict s) h).trans_eq
  rw [lintegral_const,Measure.restrict_apply_univ]

lemma freeLaw_i (he : |ε| ≤ 1) (T : ℝ) {f : Particle → ℝ} (hi : Integrable f equilibrium) :
    Integrable f (freeLaw ε T) :=
  (hi.smul_measure (c := (2:ℝ≥0∞)) (by finiteness)).mono_measure (freeLaw_le he T)

lemma freeLaw_moment (he : |ε| ≤ 1) (T : ℝ) : FirstMoment (freeLaw ε T) :=
  freeLaw_i he T equilibrium_moment

lemma shifted_int (he : |ε| ≤ 1) (T : ℝ) {f : Particle → ℝ} (hi : Integrable f equilibrium) :
    Integrable (fun p => shifted ε T p * f p) equilibrium := by
  have h := freeLaw_i he T hi
  rw [freeLaw,integrable_withDensity_iff_integrable_smul'
    (shifted_cont ε T).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [smul_eq_mul,ENNReal.toReal_ofReal (shifted_pos he T _)] using! h

lemma freeLaw_snd (he : |ε| ≤ 1) (T : ℝ) : MeasurePreserving Prod.snd (freeLaw ε T) normal := by
  refine ⟨measurable_snd,?_⟩
  rw [freeLaw_shift ε T,Measure.map_map measurable_snd (shear_cont T).measurable]
  change (freeLaw ε 0).map Prod.snd = normal
  ext s hs
  rw [Measure.map_apply measurable_snd hs,freeLaw,withDensity_apply _ (measurable_snd hs),
    ← lintegral_indicator (measurable_snd hs),equilibrium,lintegral_prod_symm _
      (((shifted_cont ε 0).measurable.ennreal_ofReal).indicator (measurable_snd hs)).aemeasurable]
  have h : ∫⁻ x, ENNReal.ofReal (density ε x) ∂angular = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (density_i ε) (ae_of_all _ (density_pos he)),
      density_total, ENNReal.ofReal_one]
  rw [← lintegral_indicator_one hs]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ s <;> simp [indicator,shifted,hv,h]

lemma freeLaw_prob (he : |ε| ≤ 1) (T : ℝ) : IsProbabilityMeasure (freeLaw ε T) := by
  constructor
  have H := congrArg (fun μ : Measure ℝ => μ univ) (freeLaw_snd he T).map_eq
  simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using! H

end Gases.RingGas.Maxwell
