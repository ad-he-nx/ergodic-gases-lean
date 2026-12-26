module

public import Gases.New.MaxwellInput
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

/- An exponential integral toward future infinity on bounded continuous functions. -/
variable {Y : Type} [TopologicalSpace Y]
abbrev Space (Y : Type) [TopologicalSpace Y] := (ℝ × Y) →ᵇ ℝ

lemma major (f : Space Y) (p : ℝ × Y) (s : ℝ) :
    ‖exp (-s) * f (p.1+s,p.2)‖ ≤ exp (-s)*‖f‖ := by
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (exp_pos _).le

lemma tail_int (f : Space Y) (p : ℝ × Y) :
    IntegrableOn (fun s => exp (-s) * f (p.1+s,p.2)) (Ioi 0) := by
  refine ((integrableOn_exp_neg_Ioi 0).mul_const ‖f‖).mono' ?_ (ae_of_all _ (major f p))
  exact Continuous.aestronglyMeasurable (by fun_prop)

lemma major_int (f : Space Y) (p : ℝ × Y) :
    ‖∫ s in Ioi (0:ℝ), exp (-s) * f (p.1+s,p.2)‖ ≤ ‖f‖ := by
  simpa only [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul] using!
    norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).mul_const ‖f‖)
      (ae_of_all _ (major f p))

variable [FirstCountableTopology Y]

def R (f : Space Y) : Space Y :=
  .ofNormedAddCommGroup (fun p => ∫ s in Ioi (0:ℝ), exp (-s) * f (p.1+s,p.2))
    (continuous_of_dominated (fun p => (tail_int f p).aestronglyMeasurable)
      (fun p => ae_of_all _ (major f p)) ((integrableOn_exp_neg_Ioi 0).mul_const ‖f‖)
      (ae_of_all _ fun _ => by fun_prop)) ‖f‖ (major_int f)

lemma R_norm (f : Space Y) : ‖R f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (major_int f)

lemma R_dist (f g : Space Y) : dist (R f) (R g) ≤ dist f g := by
  have he : R f - R g = R (f-g) := by
    ext p
    change (∫ s in Ioi (0:ℝ), exp (-s) * f (p.1+s,p.2)) -
      (∫ s in Ioi (0:ℝ), exp (-s) * g (p.1+s,p.2)) =
      (∫ s in Ioi (0:ℝ), exp (-s) * (f (p.1+s,p.2)-g (p.1+s,p.2)))
    rw [←integral_sub (tail_int f p) (tail_int g p)]
    simp_rw [mul_sub]
  rw [dist_eq_norm,dist_eq_norm,he]
  exact R_norm _
lemma R_scale (f : Space Y) (y : Y) (t : ℝ) :
    exp (-t) * R f (t,y) = ∫ s in Ioi t, exp (-s)*f (s,y) := by
  let g (s : ℝ) := exp (-s)*f (s,y)
  have hc : Continuous g := by unfold g; fun_prop
  have eq := setIntegral_map (μ := volume) (s := Ioi t) measurableSet_Ioi
    (f := g) hc.aestronglyMeasurable (measurePreserving_add_left volume t).measurable.aemeasurable
  rw [(measurePreserving_add_left volume t).map_eq,
    show (fun x => t+x) ⁻¹' Ioi t = Ioi (0:ℝ) by ext; simp] at eq
  change exp (-t) * (∫ s in Ioi (0:ℝ), exp (-s)*f (t+s,y)) = ∫ s in Ioi t, g s
  rw [eq,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp [g]
  rw [neg_add,exp_add,mul_assoc]

lemma R_deriv (f : Space Y) (y : Y) (t : ℝ) :
    HasDerivAt (fun s => exp (-s)*R f (s,y)) (-(exp (-t)*f (t,y))) t := by
  let g (s : ℝ) := exp (-s)*f (s,y)
  have hc : Continuous g := by unfold g; fun_prop
  have hi (a : ℝ) : IntegrableOn g (Ioi a) := by
    refine ((integrableOn_exp_neg_Ioi a).mul_const ‖f‖).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    dsimp only [g]
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (exp_pos _).le
  have eq : (fun s => exp (-s)*R f (s,y)) =
      fun s => (∫ x in Ioi 0, g x) - ∫ x in (0:ℝ)..s, g x := by
    ext s
    rw [R_scale]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi (hi 0) (hi s))
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _
end Gases.RingGas.Scattering

