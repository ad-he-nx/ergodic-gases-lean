module

public import Gases.New.MaxwellTransport
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
/-! A finite disintegration of a pushforward lifts along its defining
map. No inverse or measurable selection is required. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {n : ℕ} {μ : Measure Particle} {f : Particle → Particle}

def Transport.push (P : Transport n μ) (hf : Measurable f) : Transport n (μ.map f) where
  row i := (P.row i).map f
  prob i := inferInstance
  total := by
    ext s hs
    rw [Measure.finsetSum_apply,Measure.smul_apply,Measure.map_apply hf hs]
    simp_rw [Measure.map_apply hf hs]
    rw [← Measure.finsetSum_apply,P.total,Measure.smul_apply]

lemma Transport.ac (P : Transport n μ) (i : Fin n) : P.row i ≪ μ := by
  intro s hs
  have he : (∑ j, P.row j) s = 0 := by
    rw [P.total,Measure.smul_apply,hs,smul_eq_mul,mul_zero]
  rw [Measure.finsetSum_apply] at he
  exact nonpos_iff_eq_zero.mp ((Finset.single_le_sum (f := fun j => P.row j s)
    (fun _ _ => zero_le) (Finset.mem_univ i)).trans_eq he)

lemma total_density (μ : Measure Particle) (g : Fin n → Particle → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    μ.withDensity (fun x => ∑ i, g i x) = ∑ i, μ.withDensity (g i) := by
  ext s hs
  rw [withDensity_apply _ hs,Measure.finsetSum_apply,
    lintegral_finsetSum _ (fun i _ => hg i)]
  exact Finset.sum_congr rfl fun _ _ => (withDensity_apply _ hs).symm

lemma density_push (hf : Measurable f) {g : Particle → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    ← lintegral_indicator (hf hs),← lintegral_indicator hs,lintegral_map (hg.indicator hs) hf]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s
  · rw [indicator_of_mem (show x ∈ f ⁻¹' s from hx),indicator_of_mem hx]
    rfl
  · rw [indicator_of_notMem (show x ∉ f ⁻¹' s from hx),indicator_of_notMem hx]

lemma Transport.restore [IsProbabilityMeasure μ] (Q : Transport n μ) (i : Fin n) :
    μ.withDensity ((Q.row i).rnDeriv μ) = Q.row i := by
  letI : IsProbabilityMeasure (Q.row i) := Q.prob i
  letI : Measure.HaveLebesgueDecomposition (Q.row i) μ :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  exact Measure.withDensity_rnDeriv_eq _ _ (Q.ac i)

lemma Transport.total_rn [IsProbabilityMeasure μ] (Q : Transport n μ) :
    (fun x => ∑ i, (Q.row i).rnDeriv μ x) =ᵐ[μ] (fun _ => (n:ℝ≥0∞)) := by
  apply (withDensity_eq_iff_of_sigmaFinite (Measurable.aemeasurable
    (Finset.measurable_sum _ fun i _ => Measure.measurable_rnDeriv (Q.row i) μ))
    measurable_const.aemeasurable).mp
  rw [total_density _ _ (fun _ => Measure.measurable_rnDeriv _ _),withDensity_const]
  simp_rw [fun i => Q.restore i]
  exact Q.total

theorem Transport.lift [IsProbabilityMeasure μ] (hf : Measurable f)
    (Q : Transport n (μ.map f)) : ∃ P : Transport n μ, P.push hf = Q := by
  haveI : IsProbabilityMeasure (μ.map f) := inferInstance
  let g (i : Fin n) := (Q.row i).rnDeriv (μ.map f)
  let r (i : Fin n) := μ.withDensity (g i ∘ f)
  have hg (i : Fin n) : Measurable (g i) := Measure.measurable_rnDeriv _ _
  have he (i : Fin n) : (r i).map f = Q.row i :=
    (density_push hf (hg i)).trans (Q.restore i)
  have hp (i : Fin n) : IsProbabilityMeasure (r i) := by
    constructor
    rw [← preimage_univ (f := f),← Measure.map_apply hf MeasurableSet.univ,he,measure_univ]
  have ht : ∑ i, r i = (n:ℝ≥0∞) • μ := by
    unfold r
    rw [← total_density _ _ (fun i => (hg i).comp hf),← withDensity_const]
    apply withDensity_congr_ae
    exact ae_of_ae_map hf.aemeasurable (Q.total_rn)
  refine ⟨⟨r,hp,ht⟩,?_⟩
  have h : (fun i => (r i).map f) = Q.row := funext he
  cases Q
  simp only [Transport.push]
  congr 1

end Gases.RingGas.Maxwell
