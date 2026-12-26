module

public import Gases.Models

public import Gases.DisintegrPolar

@[expose] public section
/-! Disintegration of Liouville volume by a mechanical Hamiltonian.

The shell measure is a measure on the ambient phase space. For every energy
its support is in the corresponding level up to a null set. The equality
against measurable nonnegative tests is a Tonelli disintegration, including
the factor 1/(2c) and the restriction to accessible configurations. -/
noncomputable section
namespace Gases.Micro
open Real MeasureTheory Set Mechanics Filter
open scoped ENNReal

instance angle_finite : IsFiniteMeasure angle :=
  isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : X → ℝ} {c : ℝ} {f : X × Plane → ℝ≥0∞}

/- Hamiltonian c|p|² − B(x). -/

lemma param_meas (hB : Measurable B) (c E : ℝ) : Measurable (param c B E) := by
  unfold param polar rH
  fun_prop

lemma energy_meas (hB : Measurable B) (c : ℝ) : Measurable (energy c B) := by
  unfold energy norm2
  fun_prop

omit [MeasurableSpace X] in
lemma level_param (hc : 0 < c) (E : ℝ) (s : X × ℝ) (h : -B s.1 < E) :
    energy c B (param c B E s) = E := by
  have hp : 0 < (E+B s.1)/c := div_pos (by linarith) hc
  simp only [energy,param,polar_sq,rH,sq_sqrt hp.le,mul_div_cancel₀ _ hc.ne',add_sub_cancel_right]

theorem supported (hc : 0 < c) (hB : Measurable B) (E : ℝ) :
    ∀ᵐ a ∂shell μ c B E, energy c B a = E := by
  unfold shell
  apply Measure.ae_smul_measure
  apply (ae_map_iff (param_meas hB c E).aemeasurable
    (measurableSet_eq_fun (energy_meas hB c) measurable_const)).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_lt hB.neg (measurable_const (a := E))))] with a ha
  exact level_param hc E a ha

instance shell_finite [IsFiniteMeasure μ] : IsFiniteMeasure (shell μ c B E) := by
  unfold shell
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

def contribution (c : ℝ) (B : X → ℝ) (f : X × Plane → ℝ≥0∞) (x : X) (E : ℝ) :=
  (Ioi (-B x)).indicator (fun z => coeff c * ∫⁻ θ, f (param c B z (x,θ)) ∂angle) E

lemma contribution_meas (hB : Measurable B) (hf : Measurable f) :
    Measurable (Function.uncurry (contribution c B f)) := by
  have h : Measurable (fun p : (X × ℝ) × ℝ => f (param c B p.1.2 (p.1.1,p.2))) := by
    unfold param polar rH
    fun_prop
  have j : Measurable (fun x : X × ℝ => ∫⁻ θ, f (param c B x.2 (x.1,θ)) ∂angle) :=
    Measurable.lintegral_prod_right h
  have hm := (measurable_const (a := coeff c) |>.mul j).indicator
    (measurableSet_lt (hB.comp measurable_fst).neg measurable_snd)
  exact hm

lemma contributions (μ : Measure X) (hB : Measurable B) (hf : Measurable f) (c E : ℝ) :
    (∫⁻ a, f a ∂shell μ c B E) =
      ∫⁻ x, contribution c B f x E ∂μ := by
  rw [shell,lintegral_smul_measure,smul_eq_mul,lintegral_map hf (param_meas hB c E),
    lintegral_prod (fun a => f (param c B E a)) (hf.comp (param_meas hB c E)).aemeasurable,
    ← lintegral_const_mul' _ _ (show coeff c ≠ ∞ from ENNReal.ofReal_ne_top),
    ← lintegral_indicator (show MeasurableSet {x | -B x < E} from measurableSet_lt hB.neg measurable_const)]
  apply lintegral_congr
  intro x
  simp only [contribution,indicator,mem_Ioi,mem_setOf_eq]

lemma measurable_shell [SFinite μ] (hB : Measurable B) (hf : Measurable f) (c : ℝ) :
    Measurable (fun E => ∫⁻ a, f a ∂shell μ c B E) := by
  simp_rw [contributions μ hB hf]
  exact Measurable.lintegral_prod_right ((contribution_meas hB hf).comp measurable_swap)

theorem disintegrate [SFinite μ] (hc : 0 < c) (hB : Measurable B) (hf : Measurable f) :
    (∫⁻ a, f a ∂μ.prod volume) = ∫⁻ E, ∫⁻ a, f a ∂shell μ c B E := by
  rw [lintegral_prod _ hf.aemeasurable]
  simp_rw [contributions μ hB hf]
  rw [← lintegral_lintegral_swap (f := contribution c B f)
    (contribution_meas hB hf).aemeasurable]
  refine lintegral_congr fun x => ?_
  unfold contribution
  rw [lintegral_indicator measurableSet_Ioi]
  exact disintegrate_momentum hc (B x) (f := fun p => f (x,p))
    (hf.comp (measurable_const.prodMk measurable_id))

theorem disintegrate_joint [SFinite μ] (hc : 0 < c) (hB : Measurable B)
    {g : ℝ × (X × Plane) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a, g (energy c B a,a) ∂μ.prod volume) =
      ∫⁻ E, ∫⁻ a, g (E,a) ∂shell μ c B E := by
  rw [disintegrate (f := fun a => g (energy c B a,a)) hc hB (hg.comp ((energy_meas hB c).prodMk measurable_id))]
  refine lintegral_congr fun E => lintegral_congr_ae ?_
  filter_upwards [supported hc hB E] with a ha
  simp only [ha]

lemma shell_zero (μ : Measure X) (c : ℝ) (h : ∀ x, 0 < B x) :
    shell μ c B 0 = coeff c • ((μ.prod angle).map (param c B 0)) := by
  rw [shell,show {x | -B x < 0} = univ by ext; simp [h],Measure.restrict_univ]

end Gases.Micro
