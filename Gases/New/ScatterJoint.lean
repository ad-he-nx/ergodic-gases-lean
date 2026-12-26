module

public import Gases.New.ScatterField
public import Gases.New.MaxwellRelabel

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

abbrev Ticket (n : ℕ) := Fin n × Particle

def joint (P : Transport n μ) : Measure (Ticket n) :=
  (n:ℝ≥0∞)⁻¹ • ∑ i, (P.row i).map (Prod.mk i)

variable [NeZero n] (P : Transport n μ)

lemma joint_snd : MeasurePreserving Prod.snd (joint P) μ := by
  refine ⟨measurable_snd,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_snd hs,joint,Measure.smul_apply,Measure.finsetSum_apply]
  have h (i : Fin n) : (P.row i).map (Prod.mk i) (Prod.snd ⁻¹' s) = P.row i s := by
    rw [Measure.map_apply (by fun_prop) (measurable_snd hs)]
    rfl
  simp_rw [h]
  rw [←Measure.finsetSum_apply,P.total,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ←mul_assoc,ENNReal.inv_mul_cancel (by simp [NeZero.ne n]) (by finiteness),one_mul]

instance joint_prob [IsProbabilityMeasure μ] : IsProbabilityMeasure (joint P) where
  measure_univ := by
    have H := congrArg (fun m => m univ) (joint_snd P).map_eq
    simpa [Measure.map_apply measurable_snd] using! H

lemma joint_cost (g : Ticket n → ℝ) (hi : Integrable g (joint P)) :
    (∫ z, g z ∂joint P) = avg fun i => ∫ y, g (i,y) ∂P.row i := by
  have ha : Integrable g (∑ i, (P.row i).map (Prod.mk i)) :=
    (integrable_smul_measure (by simp : (n:ℝ≥0∞)⁻¹ ≠ 0) (by simp [NeZero.ne n])).mp hi
  have hb (i : Fin n) (_ : i ∈ Finset.univ) : Integrable g ((P.row i).map (Prod.mk i)) :=
    (integrable_finsetSum_measure.mp ha) i (Finset.mem_univ _)
  rw [joint,integral_smul_measure,integral_finsetSum_measure hb,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,avg,div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_map (by fun_prop) (hb i hi).aestronglyMeasurable

lemma joint_fst [IsProbabilityMeasure μ] (g : Fin n → ℝ) :
    (∫ z, g z.1 ∂joint P) = avg g := by
  have hi : Integrable (fun z : Ticket n => g z.1) (joint P) := by
    apply Integrable.smul_measure _ (by simp [NeZero.ne n])
    apply integrable_finsetSum_measure.mpr
    intro i _
    have hc : Continuous g := continuous_of_discreteTopology
    apply (integrable_map_measure (hc.comp continuous_fst).aestronglyMeasurable
      (by fun_prop : AEMeasurable (Prod.mk i) (P.row i))).mpr
    exact integrable_const (g i)
  rw [joint_cost P _ hi]
  simp

end Gases.RingGas.Scattering

