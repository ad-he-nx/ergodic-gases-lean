module

public import Gases.Models

public import Gases.Spectrum
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section
/-! Fourier reduction on the center torus. We write its position in
units of π. Hence velocity P/2 becomes P/(2π). -/
noncomputable section
namespace Gases.Dynamics
open MeasureTheory Set Filter UnitAddTorus Real

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

instance : IsProbabilityMeasure haar := by unfold haar; infer_instance
instance : haar.IsAddLeftInvariant := by unfold haar; infer_instance

def drift (P : Momentum) (t : ℝ) : Center :=
  fun i => ((P i * t / (2 * π) : ℝ) : UnitAddCircle)

lemma character_add (n : Mode) (x y : Center) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

lemma character_drift (n : Mode) (P : Momentum) (t : ℝ) :
    mFourier (-n) (drift P t) = phase (-(dot n P)) t := by
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,drift,Pi.neg_apply,
    fourier_coe_apply,← Complex.exp_add,phase,dot]
  congr 1
  push_cast
  have hn : (↑π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp
  ring

lemma character_abs (n : Mode) (x : Center) : ‖mFourier n x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

lemma constant_of_modes (f : Center → ℂ) (hm : Measurable f) (hb : ∀ s, ‖f s‖ ≤ 1)
    (hz : ∀ n : Mode, n ≠ 0 → mFourierCoeff f n = 0) :
    ∀ᵐ s ∂haar, f s = mFourierCoeff f 0 := by
  have hL : MemLp f 2 (volume : Measure Center) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hb)
  let F := hL.toLp f
  have same : ∀ n, mFourierCoeff F n = mFourierCoeff f n := by
    intro n
    apply integral_congr_ae
    filter_upwards [hL.coeFn_toLp] with s hs
    rw [show F s = f s from hs]
  have hF : F = mFourierCoeff F 0 • mFourierLp 2 (0 : Mode) := by
    apply (hasSum_mFourier_series_L2 F).unique
    apply hasSum_single
    intro n hn
    rw [same, hz n hn,zero_smul]
  have eq : F =ᵐ[volume] f := hL.coeFn_toLp
  rw [hF] at eq
  change ∀ᵐ s ∂(volume : Measure Center), f s = _
  filter_upwards [eq,Lp.coeFn_smul (mFourierCoeff F 0) (mFourierLp 2 (0 : Mode)),
      coeFn_mFourierLp 2 (0 : Mode)] with s h₁ h₂ h₃
  rw [← h₁,h₂,Pi.smul_apply,h₃,mFourier_zero,ContinuousMap.one_apply,smul_eq_mul,mul_one,same]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {Φ : ℝ → X → X}
def productAction (Φ : ℝ → X → X) (P : Momentum) (t : ℝ) (x : X × Center) :=
  (Φ t x.1, drift P t + x.2)
def coeff (F : X × Center → ℂ) (n : Mode) (x : X) := mFourierCoeff (fun s => F (x,s)) n

variable {F : X × Center → ℂ} {P : Momentum}
lemma coeff_measurable (hm : Measurable F) (n : Mode) : Measurable (coeff F n) := by
  have he : Measurable (fun z : X × Center => mFourier (-n) z.2 • F z) :=
    ((mFourier (-n)).continuous.measurable.comp measurable_snd).smul hm
  exact he.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace X] in
lemma coeff_bound (hb : ∀ z, ‖F z‖ ≤ 1) (n : Mode) (x : X) : ‖coeff F n x‖ ≤ 1 := by
  have h : ∀ᵐ s ∂(volume : Measure Center), ‖mFourier (-n) s • F (x,s)‖ ≤ 1 := by
    apply Eventually.of_forall
    intro s
    rw [norm_smul,character_abs,one_mul]
    exact hb _
  simpa only [probReal_univ, mul_one] using! norm_integral_le_of_norm_le_const h

lemma coeff_eigen (hi : ∀ t, ∀ᵐ z ∂μ.prod haar, F (productAction Φ P t z) = F z)
    (n : Mode) (t : ℝ) :
    ∀ᵐ x ∂μ, coeff F n (Φ t x) = phase (-(dot n P)) t * coeff F n x := by
  filter_upwards [Measure.ae_ae_of_ae_prod (hi t)] with x hx
  unfold coeff mFourierCoeff
  simp only [smul_eq_mul]
  rw [← integral_add_left_eq_self (fun s => mFourier (-n) s * F (Φ t x,s)) (drift P t),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx] with s hs
  change F (Φ t x,drift P t + s) = F (x,s) at hs
  rw [hs,character_add,character_drift,mul_assoc]

lemma product_preserves [IsFiniteMeasure μ] (hp : Preserves μ Φ) (P : Momentum) :
    Preserves (μ.prod haar) (productAction Φ P) :=
  fun t => (hp t).prod (measurePreserving_add_left haar (drift P t))

end Gases.Dynamics
