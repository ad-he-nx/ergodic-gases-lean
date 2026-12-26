module

public import Gases.New.WindingCylinder

@[expose] public section
/-! A global change of variables on the cylinder, including the
normalization of angular Haar measure and all seam crossings. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Change
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

variable {U : Plane → Plane} {Φ : Particle → Particle}

theorem area (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U)
    (p : Function.Periodic U period) {g : Particle → ℝ≥0∞} (m : Measurable g) :
    ENNReal.ofReal (2*π) * (∫⁻ y, g y ∂angular.prod volume) =
    ∫⁻ x in strip, ENNReal.ofReal (jac U x) * g (wrap (move U x)) := by
  rw [←lifted_integral m]
  have h (z : Deck) (x : Plane) : g (wrap (z +ᵥ x)) = g (wrap x) := by
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp z.property
    change g (wrap (z.val + x)) = g (wrap x)
    rw [←hk,add_comm,wrap_shift]
  haveI : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  haveI : VAddInvariantMeasure Deck Plane volume :=
    ⟨fun l B _ => measure_preimage_add volume (l:Plane) B⟩
  refine (fundamental.setLIntegral_eq (image_domain l p) (g ∘ wrap) h).trans ?_
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume strip_meas
    (fun x _ => ((smooth s).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    (homeo l).injective.injOn (g ∘ wrap)

theorem cylinder_push (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U)
    (p : Function.Periodic U period) (eq : ∀ x, Φ (wrap x) = wrap (move U x))
    {f g : Particle → ℝ} (mf : Measurable f) (mg : Measurable g)
    (formula : ∀ x, f (wrap x) = jac U x * g (wrap (move U x))) :
    ((angular.prod volume).withDensity (fun y => ENNReal.ofReal (f y))).map Φ =
      (angular.prod volume).withDensity (fun y => ENNReal.ofReal (g y)) := by
  have C : Continuous Φ := by
    rw [quotient_wrap.continuous_iff,show Φ ∘ wrap = wrap ∘ move U from funext eq]
    exact continuous_wrap.comp (smooth s).continuous
  ext A m
  rw [Measure.map_apply C.measurable m,withDensity_apply _ (C.measurable m),withDensity_apply _ m,
    ← lintegral_indicator (C.measurable m),← lintegral_indicator m]
  apply (ENNReal.mul_right_inj (a:=ENNReal.ofReal (2*π)) (by positivity)
    ENNReal.ofReal_ne_top).mp
  rw [←lifted_integral (mf.ennreal_ofReal.indicator (C.measurable m)),
    area s l p (mg.ennreal_ofReal.indicator m)]
  apply lintegral_congr
  intro x
  by_cases a : wrap (move U x) ∈ A
  · have b : wrap x ∈ Φ ⁻¹' A := by rwa [mem_preimage,eq]
    rw [indicator_of_mem a,indicator_of_mem b,formula,ENNReal.ofReal_mul (jac_pos s l _).le]
  · have b : wrap x ∉ Φ ⁻¹' A := by rwa [mem_preimage,eq]
    rw [indicator_of_notMem a,indicator_of_notMem b,mul_zero]

theorem smooth_change (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U)
    (p : Function.Periodic U period) (eq : ∀ x, Φ (wrap x) = wrap (move U x))
    {f : Particle → ℝ} (sf : ContDiff ℝ ∞ (f ∘ wrap)) (pos : ∀ y, 0 < f y) :
    ∃ g : Particle → ℝ, Continuous g ∧ (∀ y, 0 < g y) ∧ ContDiff ℝ ∞ (g ∘ wrap) ∧
      (∀ x, f (wrap x) = jac U x * g (wrap (move U x))) ∧
      ((angular.prod volume).withDensity (fun y => ENNReal.ofReal (f y))).map Φ =
        (angular.prod volume).withDensity (fun y => ENNReal.ofReal (g y)) := by
  let V := (homeo l).symm
  let G (x : Plane) := f (wrap (V x)) / jac U (V x)
  have gs : ContDiff ℝ ∞ G :=
    (sf.div (jac_smooth s l) (fun x => (jac_pos s l x).ne')).comp (inverse_smooth s l)
  have gp (x : Plane) (k : ℤ) : G (x+k • period) = G x := by
    unfold G V
    rw [inverse_add l p,wrap_shift,jac_add s p]
  have gz (x) : 0 < G x := div_pos (pos _) (jac_pos s l _)
  obtain ⟨g,c,z,h⟩ := descend G gs gp gz
  have formula : ∀ x, f (wrap x) = jac U x * g (wrap (move U x)) := by
    intro x
    have v : V (move U x) = x := (homeo l).symm_apply_apply x
    change f (wrap x) = jac U x * (g ∘ wrap) (move U x)
    rw [h]
    unfold G
    rw [v,mul_comm,div_mul_cancel₀ _ (jac_pos s l x).ne']
  exact ⟨g,c,z,h.symm ▸ gs,formula,cylinder_push s l p eq
    (quotient_wrap.continuous_iff.mpr sf.continuous).measurable c.measurable formula⟩

end Gases.RingGas.Maxwell.Change
