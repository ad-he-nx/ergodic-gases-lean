module

public import Gases.Models

public import Gases.DisintegrWindow

@[expose] public section
/-! The wall quotient carries the microcanonical probability at energy zero.
The factor four is computed before normalization, including the angular
change of variables under each reflection. -/
noncomputable section
namespace Gases.Micro
open MeasureTheory Real Set Function Dynamics Surface Mechanics Pole ODE Filter
open scoped ENNReal

variable {P : ℝ → ℝ → ℝ} {e t : ℝ}

instance intervalBase_finite : IsFiniteMeasure intervalBase := by
  unfold intervalBase
  infer_instance

def intervalB (P : ℝ → ℝ → ℝ) (t e : ℝ) (q : Plane) :=
  -(W q.1 + W q.2 + V P t e q.1 q.2)

lemma intervalB_eq (P : ℝ → ℝ → ℝ) (t e : ℝ) (q : Plane) :
    intervalB P t e q = A P t e q.1 q.2 := by rw [intervalB,total_potential,neg_neg]

lemma intervalB_pos (P : ℝ → ℝ → ℝ) (t e : ℝ) (q : Plane) :
    0 < intervalB P t e q := by rw [intervalB_eq]; apply A_pos

lemma intervalB_meas (d : Data P t e) : Measurable (intervalB P t e) := by
  rw [show intervalB P t e = asMap (A P t e) from funext (intervalB_eq P t e)]
  exact (A_smooth d).continuous.measurable

lemma sqrt_A (P : ℝ → ℝ → ℝ) (t e x y : ℝ) :
    √(A P t e x y) = exp (metricLog P t e x y) := by
  rw [A,two_mul,exp_add,← sq,sqrt_sq (exp_pos _).le]

lemma wall_param (P : ℝ → ℝ → ℝ) (t e : ℝ) (q : Plane)
    (hx : q.1 ∈ Ioo 0 π) (hy : q.2 ∈ Ioo 0 π) (θ : ℝ) :
    wallPhysical (metricLog P t e) (q,θ) = param (1/2) (intervalB P t e) 0 (q,θ) := by
  simp only [wallPhysical,fold_id (Ioo_subset_Icc_self hx),fold_id (Ioo_subset_Icc_self hy),
    wallVel,sin_pos_of_mem_Ioo hx,sin_pos_of_mem_Ioo hy,ite_true,momentum,amplitude,asMap,
    param,rH,intervalB_eq,zero_add,sqrt_div (A_pos _ _ _ _ _).le,sqrt_A,wallK]

def wallTest (P : ℝ → ℝ → ℝ) (t e : ℝ) (f : Plane × Plane → ℝ≥0∞) (x y θ : ℝ) :=
  f (wallPhysical (metricLog P t e) ((x,y),θ))

lemma wallTest_period (P : ℝ → ℝ → ℝ) (t e : ℝ) (f : Plane × Plane → ℝ≥0∞) (x y : ℝ) :
    Periodic (wallTest P t e f x y) (2*π) := by
  intro θ
  simpa only [Prod.mk_add_mk,Prod.mk_zero_zero,add_zero] using!
    congrArg f ((wall_deck P t e).dir ((x,y),θ))

lemma wallTest_reflectX (d : Data P t e) (f : Plane × Plane → ℝ≥0∞) (x y : ℝ) :
    (∫⁻ θ, wallTest P t e f (2*π-x) y θ ∂angle) =
      ∫⁻ θ, wallTest P t e f x y θ ∂angle := by
  rw [← angle_reflect (wallTest_period P t e f (2*π-x) y) π]
  apply lintegral_congr
  intro θ
  have H := wallObs_resp d _ _ (ReflectRel.horizontal ((x,y),θ))
  rw [wallObs_proj,wallObs_proj] at H
  have J := (wall_deck P t e).x (mirrorX ((x,y),θ))
  simp only [Prod.mk_add_mk,mirrorX,Surface.px,add_zero,neg_add_eq_sub] at J
  exact congrArg f (J.trans H.symm)

lemma wallTest_reflectY (d : Data P t e) (f : Plane × Plane → ℝ≥0∞) (x y : ℝ) :
    (∫⁻ θ, wallTest P t e f x (2*π-y) θ ∂angle) =
      ∫⁻ θ, wallTest P t e f x y θ ∂angle := by
  rw [← angle_reflect (wallTest_period P t e f x (2*π-y)) 0]
  apply lintegral_congr
  intro θ
  rw [zero_sub]
  have H := wallObs_resp d _ _ (ReflectRel.vertical ((x,y),θ))
  rw [wallObs_proj,wallObs_proj] at H
  have J := (wall_deck P t e).y (mirrorY ((x,y),θ))
  simp only [Prod.mk_add_mk,mirrorY,Surface.py,add_zero,neg_add_eq_sub] at J
  exact congrArg f (J.trans H.symm)

lemma wall_fold_integral (d : Data P t e) (f : Plane × Plane → ℝ≥0∞) :
    (∫⁻ x, ∫⁻ y, ∫⁻ θ, wallTest P t e f x y θ ∂angle ∂angle ∂angle) =
      4 * ∫⁻ x, ∫⁻ y, ∫⁻ θ, f (param (1/2) (intervalB P t e) 0 ((x,y),θ))
        ∂angle ∂wallAxis ∂wallAxis := by
  have H (x : ℝ) :
      (∫⁻ y, ∫⁻ θ, wallTest P t e f (2*π-x) y θ ∂angle ∂angle) =
      ∫⁻ y, ∫⁻ θ, wallTest P t e f x y θ ∂angle ∂angle :=
    lintegral_congr (wallTest_reflectX d f x)
  rw [mirror_integral H]
  simp_rw [fun x => mirror_integral (g := fun y => ∫⁻ θ, wallTest P t e f x y θ ∂angle)
    (wallTest_reflectY d f x)]
  rw [lintegral_const_mul' _ _ (by norm_num),← mul_assoc,show (2:ℝ≥0∞)*2 = 4 by norm_num]
  apply congrArg (fun z : ℝ≥0∞ => 4*z)
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro x hx
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro y hy
  exact lintegral_congr (fun θ => congrArg f (wall_param P t e (x,y) hx hy θ))

lemma box_integral (μ : Measure ℝ) [SFinite μ] {g : State → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g p ∂(μ.prod μ).prod angle) =
      ∫⁻ x, ∫⁻ y, ∫⁻ θ, g ((x,y),θ) ∂angle ∂μ ∂μ := by
  rw [lintegral_prod _ hg.aemeasurable,lintegral_prod _
    (Measurable.lintegral_prod_right' hg).aemeasurable]

lemma box_volume (N : ℕ) :
    spaceVol.restrict (box N) =
      (((volume : Measure ℝ).restrict (Ico 0 (side N))).prod
       ((volume : Measure ℝ).restrict (Ico 0 (side N)))).prod angle := by
  rw [angle,Measure.prod_restrict,Measure.prod_restrict]
  rfl

theorem wall_raw (d : Data P t e) :
    (spaceVol.restrict (box 1)).map (wallPhysical (metricLog P t e)) =
      (4 : ℝ≥0∞) • ((intervalBase.prod angle).map (param (1/2) (intervalB P t e) 0)) := by
  have hbox : spaceVol.restrict (box 1) = (angle.prod angle).prod angle := by
    rw [box_volume,side,one_smul,angle]
  have hw := wallPhysical_meas (log_smooth d)
  have hp := param_meas (intervalB_meas d) (1/2) 0
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [hbox,lintegral_map hf hw,lintegral_smul_measure,smul_eq_mul,lintegral_map hf hp,
    box_integral (g := fun p => f (wallPhysical (metricLog P t e) p)) angle (hf.comp hw),
    intervalBase,box_integral (g := fun p => f (param (1/2) (intervalB P t e) 0 p))
      wallAxis (hf.comp hp)]
  exact wall_fold_integral d f

/-- The probability on physical states is the normalized Liouville shell.
In particular the convention at a point of reflection does not add wall mass. -/
theorem interval_microcanonical (d : Data P t e) :
    intervalMeasure.map (wallProject d) =
      Dynamics.normalize (shell intervalBase (1/2) (intervalB P t e) 0) := by
  have hm := wallProject_measurable d
  have hi := identify_meas ReflectRel
  have hp := (proj_cont 1).measurable
  rw [intervalMeasure,factorVolume,Measure.map_map hm hi,normalize_map _ (hm.comp hi),
    flat,Measure.map_map (hm.comp hi) hp,
    show (wallProject d ∘ identify ReflectRel) ∘ proj 1 = wallPhysical (metricLog P t e)
      from funext (wallProject_mk d),wall_raw d,normalize_smul _ (by norm_num) (by norm_num),
    shell_zero _ _ (intervalB_pos P t e),normalize_coeff _ (by norm_num)]

theorem interval_disintegration (d : Data P t e)
    {g : ℝ × (Plane × Plane) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a, g (energy (1/2) (intervalB P t e) a,a) ∂intervalBase.prod volume) =
      ∫⁻ E, ∫⁻ a, g (E,a) ∂shell intervalBase (1/2) (intervalB P t e) E :=
  disintegrate_joint (by norm_num) (intervalB_meas d) hg

end Gases.Micro
