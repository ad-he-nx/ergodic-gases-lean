module

public import Gases.TorusFlow
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section
/-! Invariance under the new parametrization. The integral of an observable
over a fixed length of the new clock is a primitive for the difference of
its translates. Integrating its old-time derivative proves invariance. -/
noncomputable section
namespace Gases.Dynamics
open MeasureTheory Set Filter Topology Surface
variable {X : Type*} [TopologicalSpace X] {Φ Ψ : ℝ → X → X}

lemma TorusAction.atTime (h : Surface.TorusAction Φ) (s : ℝ) : Continuous (Φ s) :=
  h.joint.comp (continuous_const.prodMk continuous_id)

def primitive (Ψ : ℝ → X → X) (f : X → ℝ) (s : ℝ) (x : X) :=
  ∫ u in (0:ℝ)..s, f (Ψ u x)

lemma primitive_cont [FirstCountableTopology X] (h : Surface.TorusAction Ψ)
    {f : X → ℝ} (hf : Continuous f) (s : ℝ) : Continuous (primitive Ψ f s) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x u => f (Ψ u x)) (hf.comp (h.joint.comp continuous_swap)) _ _

lemma primitive_shift (h : Surface.TorusAction Ψ) {f : X → ℝ} (hf : Continuous f)
    (s : ℝ) (x : X) (t : ℝ) :
    HasDerivAt (fun u => primitive Ψ f s (Ψ u x))
      (f (Ψ s (Ψ t x)) - f (Ψ t x)) t := by
  let g (r : ℝ) := f (Ψ r x)
  have hc : Continuous g := hf.comp (h.joint.comp (continuous_id.prodMk continuous_const))
  have hd (v : ℝ) : HasDerivAt (fun b => ∫ r in (0:ℝ)..b, g r) (g v) v :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he (u : ℝ) : primitive Ψ f s (Ψ u x) =
      (∫ v in (0:ℝ)..s+u, g v) - ∫ v in (0:ℝ)..u, g v := by
    simp only [primitive,h.action]
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    simpa only [zero_add,g] using! (intervalIntegral.integral_comp_add_right (a := 0) (b := s) g u)
  rw [funext he,h.action]
  simpa only [Function.comp_def,mul_one] using!
    ((hd (s+t)).comp t ((hasDerivAt_id' t).const_add s)).sub (hd t)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X}

lemma integrable_compact [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

lemma mean_deriv_zero [IsFiniteMeasure μ] (h : Surface.TorusAction Φ) (hp : Preserves μ Φ)
    {H D : X → ℝ} (hH : Continuous H) (hD : Continuous D)
    (hd : ∀ x t, HasDerivAt (fun r => H (Φ r x)) (D (Φ t x)) t) :
    ∫ x, D x ∂μ = 0 := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  have eq (s : ℝ) : (∫ x, H (Φ s x) ∂μ) = ∫ x, H x ∂μ :=
    (integral_map (hp s).measurable.aemeasurable hH.aestronglyMeasurable).symm.trans
      (by rw [(hp s).map_eq])
  have der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => H (Φ r x)) (F' := fun r x => D (Φ r x)) (x₀ := (0:ℝ)) (μ := μ)
    (s := univ) (bound := fun _ => B) univ_mem
    (Eventually.of_forall fun s => (hH.comp (TorusAction.atTime h s)).aestronglyMeasurable)
    (integrable_compact (hH.comp (TorusAction.atTime h 0)))
    (hD.comp (TorusAction.atTime h 0)).aestronglyMeasurable
    (Eventually.of_forall fun x s _ => hB (Φ s x) trivial)
    (integrable_const _) (Eventually.of_forall fun x s _ => hd x s)).2
  simp only [h.start,eq] at der
  exact der.unique (hasDerivAt_const _ _)

def weighted (ν : Measure X) (b : X → ℝ) := ν.withDensity (fun x => ENNReal.ofReal (b x))

lemma weighted_finite [IsFiniteMeasure ν] {b : X → ℝ} (hb : Continuous b) :
    (∀ x, 0 < b x) → IsFiniteMeasure (weighted ν b) := fun pos =>
  isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable hb.aestronglyMeasurable
    (Eventually.of_forall fun x => (pos x).le)).mpr (integrable_compact hb))

variable [SecondCountableTopology X] [HasOuterApproxClosed X] [IsFiniteMeasure ν]

theorem preserves_clock (h : Surface.TorusAction Φ) (j : Surface.TorusAction Ψ)
    {b : X → ℝ} (hb : Continuous b) (pos : ∀ x, 0 < b x) (hp : Preserves (weighted ν b) Φ)
    (clock : ∀ x, ∃ σ : ℝ → ℝ, (∀ t, HasDerivAt σ ((b (Φ t x))⁻¹) t) ∧
        ∀ t, Φ t x = Ψ (σ t) x) : Preserves ν Ψ := by
  letI : IsFiniteMeasure (weighted ν b) := weighted_finite hb pos
  intro s
  have hs := TorusAction.atTime j s
  refine ⟨hs.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro f
  let D (x : X) := (f (Ψ s x) - f x) * (b x)⁻¹
  have hc : Continuous D :=
    ((f.continuous.comp hs).sub f.continuous).mul (hb.inv₀ (fun x => (pos x).ne'))
  have hd (x : X) (t : ℝ) : HasDerivAt (fun u => primitive Ψ f s (Φ u x)) (D (Φ t x)) t := by
    obtain ⟨σ,dσ,eσ⟩ := clock x
    have H := (primitive_shift j f.continuous s x (σ t)).comp t (dσ t)
    simp only [Function.comp_def,← eσ] at H
    exact H
  have zero := mean_deriv_zero h hp (primitive_cont j f.continuous s) hc hd
  rw [weighted,integral_withDensity_eq_integral_toReal_smul hb.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at zero
  have he (x : X) : (ENNReal.ofReal (b x)).toReal • D x = f (Ψ s x) - f x := by
    rw [ENNReal.toReal_ofReal (pos x).le,smul_eq_mul]
    unfold D
    have := (pos x).ne'
    field_simp
  simp_rw [he] at zero
  rw [integral_sub (integrable_compact (f := fun x => f (Ψ s x)) (f.continuous.comp hs)) (f.integrable ν)] at zero
  rw [integral_map hs.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact sub_eq_zero.mp zero

end Gases.Dynamics
