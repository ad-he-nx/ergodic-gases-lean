module

public import Gases.New.ScatterProfile
public import Gases.New.MaxwellKR

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

namespace Data
variable (h : Data κ ε)

def law (t : ℝ) : Measure Particle := (freeLaw ε 0).map (h.profile t)

instance law_prob (t : ℝ) : IsProbabilityMeasure (h.law t) :=
  haveI := freeLaw_prob h.unit 0
  by unfold law; infer_instance

lemma law_moment (t : ℝ) : FirstMoment (h.law t) := by
  apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable
    (fun p : Particle => |p.2|) (h.law t)) (h.profile_space t).measurable.aemeasurable).mpr
  exact h.V_int t

lemma test_bound (t : ℝ) {f : Particle → ℝ} (hi : Integrable f (h.law t))
    (hj : Integrable f (freeLaw ε t)) (hl : ∀ x y, |f x - f y| ≤ cost x y) :
    |(∫ p, f p ∂h.law t) - ∫ p, f p ∂freeLaw ε t| ≤ 2*(κ*ε)*exp (-t) := by
  haveI := freeLaw_prob h.unit 0
  rw [freeLaw_shift] at hj ⊢
  rw [law,integral_map (h.profile_space _).measurable.aemeasurable hi.aestronglyMeasurable,
    integral_map (shear_cont _).measurable.aemeasurable hj.aestronglyMeasurable,
    ←integral_sub (f := fun x => f (h.profile t x)) (g := fun x => f (shear t x)) ((integrable_map_measure hi.aestronglyMeasurable
      (h.profile_space t).measurable.aemeasurable).mp hi)
        ((integrable_map_measure hj.aestronglyMeasurable
          (shear_cont t).measurable.aemeasurable).mp hj)]
  exact abs_avg_le fun p => (hl _ _).trans (h.profile_bound t p)

lemma transfer (t : ℝ) (F : Probe) :
    |(∫ x, F.eval x ∂h.law t) - ∫ x, F.eval x ∂freeLaw ε t| ≤ 2*(κ*ε)*exp (-t) := by
  haveI := freeLaw_prob h.unit t
  exact h.test_bound t (general_integrable (h.law_moment t) F)
    (general_integrable (freeLaw_moment h.unit t) F) F.lip

lemma compare [NeZero n] (t : ℝ) (p : Gas n) :
    wasserstein (h.law t) p ≤ wasserstein (freeLaw ε t) p + 2*(κ*ε)*exp (-t) := by
  haveI := freeLaw_prob h.unit t
  apply (control_law_iff (h.law_moment t)).mp
  intro F
  apply (abs_sub_le _ (∫ x, F.eval x ∂freeLaw ε t) _).trans
  apply add_le_add (general_wasserstein (freeLaw_moment h.unit t) p F)
  rw [abs_sub_comm]
  exact h.transfer _ _
end Data
end Gases.RingGas.Scattering

