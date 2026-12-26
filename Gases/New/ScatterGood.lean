module

public import Gases.New.ScatterJoint

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

variable {ν : Measure (Ticket n)} {D B : ℝ → Ticket n → ℝ} {a b c : ℝ}
def mean (ν : Measure (Ticket n)) (D : ℝ → Ticket n → ℝ) (s : ℝ) := ∫ z, D s z ∂ν

structure Good (ν : Measure (Ticket n)) (D : ℝ → Ticket n → ℝ) : Prop where
  nn : ∀ t z, 0 ≤ D t z
  cont : Continuous (Function.uncurry D)
  int : ∀ t, Integrable (D t) ν
  avg : Continuous (mean ν D)

namespace Good

lemma nonneg (h : Good ν D) (t : ℝ) : 0 ≤ mean ν D t := integral_nonneg (h.nn t)

lemma time (h : Good ν D) (z : Ticket n) : Continuous (fun t => D t z) :=
  h.cont.comp (continuous_id.prodMk continuous_const)

lemma add (h : Good ν D) (k : Good ν B) : Good ν (fun t z => D t z + B t z) := by
  refine ⟨fun t z => add_nonneg (h.nn t z) (k.nn t z),h.cont.add k.cont,
    fun t => (h.int t).add (k.int t),?_⟩
  unfold mean
  simp_rw [integral_add (h.int _) (k.int _)]
  exact h.avg.add k.avg

lemma scale (h : Good ν D) (ha : 0 ≤ a) : Good ν (fun t z => a*D t z) := by
  refine ⟨fun t z => mul_nonneg ha (h.nn t z),continuous_const.mul h.cont,
    fun t => (h.int t).const_mul _,?_⟩
  unfold mean
  simp_rw [integral_const_mul]
  exact continuous_const.mul h.avg

lemma of_bound (hc : Continuous (Function.uncurry D)) (hn : ∀ t z, 0 ≤ D t z)
    (hb : ∀ T, ∃ f, Integrable f ν ∧ ∀ t, |t| ≤ T → ∀ z, D t z ≤ f z) :
    Good ν D := by
  have hc' (t : ℝ) : Continuous (D t) := hc.comp (continuous_const.prodMk continuous_id)
  refine ⟨hn,hc,fun t => ?_, continuous_iff_continuousAt.mpr fun t => ?_⟩
  · obtain ⟨f,hi,hf⟩ := hb |t|
    exact hi.mono' (hc' t).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hn t z)]; exact hf t le_rfl z)
  · obtain ⟨f,hi,hf⟩ := hb (|t|+1)
    refine continuousAt_of_dominated (F := D)
      (Eventually.of_forall fun s => (hc' s).aestronglyMeasurable) ?_ hi
      (ae_of_all _ fun z => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt)
    filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds
      (show |id t| < |t|+1 by simp))] with s hs
    exact ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hn s z)]; exact hf s hs.le z

variable [IsProbabilityMeasure ν]

lemma product (h : Good ν D) (a b : ℝ) :
    Integrable (Function.uncurry D) ((volume.restrict (Ioc a b)).prod ν) := by
  apply (integrable_prod_iff h.cont.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ h.int,?_⟩
  change Integrable (fun t => ∫ z, ‖D t z‖ ∂ν) (volume.restrict (Ioc a b))
  simp_rw [Real.norm_of_nonneg (h.nn _ _)]
  exact h.avg.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma integrate (h : Good ν D) (hab : a ≤ b) :
    (∫ z, (∫ t in a..b, D t z) ∂ν) = ∫ t in a..b, mean ν D t := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (integral_integral_swap (h.product a b)).symm

lemma swap_i (h : Good ν D) (hab : a ≤ b) :
    Integrable (fun z => ∫ t in a..b, D t z) ν := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (h.product a b).integral_prod_right

end Good
end Gases.RingGas.Scattering

