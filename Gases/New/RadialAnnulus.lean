module

public import Gases.New.RadialPower

@[expose] public section
/-! Exact integration of functions frozen on velocity rays, on the annulus
appearing in an energy slab. -/
noncomputable section
namespace Gases.RingGas.Radial
open Set Real Filter Topology MeasureTheory Metric Module
open scoped ENNReal

variable {n : ℕ} {a δ : ℝ} {f : Hyper n → ℝ}

def unitVol (n : ℕ) := volume.real (ball (0 : Hyper n) 1)

lemma unitVol_pos (n : ℕ) : 0 < unitVol n :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

def ann (n : ℕ) (a δ : ℝ) : Set (Hyper n) :=
  ball 0 √(a+2*δ) \ ball 0 √a

lemma ann_meas (n : ℕ) (a δ : ℝ) : MeasurableSet (ann n a δ) :=
  isOpen_ball.measurableSet.diff isOpen_ball.measurableSet

lemma ann_finite (n : ℕ) (a δ : ℝ) : volume (ann n a δ) < ∞ :=
  lt_of_le_of_lt (measure_mono diff_subset) measure_ball_lt_top

lemma mem_ann {v : Hyper n} : v ∈ ann n a δ ↔ √a ≤ ‖v‖ ∧ ‖v‖ < √(a+2*δ) := by
  simp [ann,mem_ball,and_comm]

lemma nested_ball (n : ℕ) (a : ℝ) (hd : 0 ≤ δ) :
    ball (0 : Hyper n) √a ⊆ ball 0 √(a+2*δ) :=
  ball_subset_ball (sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))

def radial (a : ℝ) (v : Hyper n) := (√a / ‖v‖) • v

lemma radial_meas (a : ℝ) : Measurable (radial (n := n) a) :=
  (measurable_const.div measurable_id.norm).smul measurable_id

lemma radial_scale (a : ℝ) {r : ℝ} (hr : 0 < r) (v : Hyper n) :
    radial a (r • v) = radial a v := by
  rw [radial,radial,norm_smul,Real.norm_of_nonneg hr.le,smul_smul]
  congr 1
  rw [div_mul_eq_div_div,div_mul_eq_mul_div,div_mul_cancel₀ _ hr.ne']

lemma radial_norm (a : ℝ) {v : Hyper n} (hv : v ≠ 0) : ‖radial a v‖ = √a := by
  rw [radial,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]

lemma radial_mem (a : ℝ) (v : Hyper n) : radial a v ∈ closedBall 0 √a := by
  by_cases hv : v = 0
  · simp [hv,radial,sqrt_nonneg]
  simp [mem_closedBall,radial_norm a hv]

lemma radial_dist {v : Hyper n} (ha : 0 < a) (hv : √a ≤ ‖v‖) :
    dist v (radial a v) = ‖v‖ - √a := by
  have hn := (sqrt_pos.mpr ha).trans_le hv
  rw [dist_eq_norm,radial]
  rw [show v - (√a / ‖v‖) • v = (1-√a / ‖v‖) • v by rw [sub_smul,one_smul],
    norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hn).mpr hv)),
    sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']

lemma frozen_int (a : ℝ) (hf : Continuous f) (s : Set (Hyper n))
    (hs : volume s < ∞) : IntegrableOn (fun v => f (radial a v)) s := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Hyper n) √a).exists_bound_of_continuousOn
    hf.continuousOn
  haveI : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.ne
  exact (integrable_const C).mono' (hf.measurable.comp (radial_meas a)).aestronglyMeasurable
    (Eventually.of_forall fun v => hC _ (radial_mem a v))

lemma average_eq (n : ℕ) (g : Hyper n → ℝ) :
    (∫ v in ball (0 : Hyper n) 1, g v) = unitVol n * ∫ v, g v ∂diskLaw n := by
  rw [diskLaw,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]
  change _ = unitVol n * ((unitVol n)⁻¹ * _)
  rw [mul_inv_cancel_left₀ (unitVol_pos n).ne']

lemma frozen_ball (f : Hyper n → ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ v in ball (0 : Hyper n) r, f (radial a v)) =
      r ^ finrank ℝ (Hyper n) * (unitVol n * ∫ v, f (radial a v) ∂diskLaw n) := by
  let e : Hyper n ≃ᵐ Hyper n := (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
  have em : (volume : Measure (Hyper n)).map e = ENNReal.ofReal
      |(r ^ finrank ℝ (Hyper n))⁻¹| • volume :=
    Measure.map_addHaar_smul volume hr.ne'
  have es : e ⁻¹' ball 0 r = ball 0 1 := by
    ext v
    change r • v ∈ ball (0 : Hyper n) r ↔ _
    simp only [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_lt_iff_lt_one_right hr
  have eg (v : Hyper n) : radial a (e v) = radial a v := radial_scale a hr v
  have H := setIntegral_map_equiv (μ := volume) e (fun v => f (radial a v)) (ball 0 r)
  rw [em,es,Measure.restrict_smul,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (by positivity)] at H
  simp only [eg] at H
  rw [← average_eq n (fun v => f (radial a v))]
  rw [← H,mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]

variable [NeZero n]

lemma volume_ann [Nontrivial (Hyper n)] (ha : 0 < a) (hd : 0 < δ) :
    volume.real (ann n a δ) / δ = dq n a δ * unitVol n := by
  rw [ann,measureReal_diff (nested_ball n a hd.le) isOpen_ball.measurableSet
    measure_ball_lt_top.ne,Measure.real,Measure.real,
    Measure.addHaar_ball _ _ (sqrt_nonneg _),Measure.addHaar_ball _ _ (sqrt_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),powerR_eq n (by positivity),powerR_eq n ha.le,
    dq,unitVol,Measure.real]
  ring

lemma frozen_ann (hf : Continuous f) (ha : 0 < a) (hd : 0 < δ) :
    (∫ v in ann n a δ, f (radial a v)) / δ =
      dq n a δ * (unitVol n * ∫ v, f (radial a v) ∂diskLaw n) := by
  rw [ann,setIntegral_sdiff isOpen_ball.measurableSet
    (frozen_int a hf _ measure_ball_lt_top) (nested_ball n a hd.le),
    frozen_ball _ _ (sqrt_pos.mpr (by positivity)),frozen_ball _ _ (sqrt_pos.mpr ha),
    powerR_eq n (by positivity),powerR_eq n ha.le,dq]
  ring

end Gases.RingGas.Radial
