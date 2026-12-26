module

public import Gases.Models

public import Gases.New.MaxwellPowerResult
public import Gases.New.RingObservations

@[expose] public section
/-! A probability coupling between a sampled label and a Maxwellian
particle. Its tensor products have exactly the desired marginals. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {n k : ℕ} [NeZero n] (Q : Transport n equilibrium)
abbrev Link (n : ℕ) := Fin n × Particle

def paired (Q : Transport n equilibrium) : Measure (Link n) :=
  (n:ℝ≥0∞)⁻¹ • ∑ i, (Q.row i).map (fun p => (i,p))
def links (k : ℕ) (Q : Transport n equilibrium) :=
  Measure.pi (fun _ : Fin k => paired Q)

def linksLeft (x : Fin k → Link n) (i : Fin k) := (x i).1
def linksRight (x : Fin k → Link n) (i : Fin k) := (x i).2

lemma pair_right : MeasurePreserving Prod.snd (paired Q) equilibrium := by
  refine ⟨measurable_snd,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_snd hs,paired,Measure.smul_apply,Measure.finsetSum_apply]
  have h (i : Fin n) : (Q.row i).map (fun p => (i,p)) (Prod.snd ⁻¹' s) = Q.row i s := by
    rw [Measure.map_apply (by fun_prop) (measurable_snd hs)]
    rfl
  simp_rw [h]
  rw [← Measure.finsetSum_apply,Q.total,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.inv_mul_cancel_left (by simp [NeZero.ne n]) (by finiteness)]

instance : IsProbabilityMeasure (paired Q) := by
  constructor
  have H := congrArg (fun μ : Measure Particle => μ univ) (pair_right Q).map_eq
  simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using! H
instance : IsProbabilityMeasure (links k Q) := by unfold links; infer_instance
instance : IsProbabilityMeasure (iid k) := by unfold iid; infer_instance

lemma joint_right : MeasurePreserving (linksRight (k := k)) (links k Q) (iid k) :=
  measurePreserving_pi _ _ (fun _ => pair_right Q)
lemma pair_eval (i : Fin k) : MeasurePreserving (fun x : Fin k → Link n => x i)
    (links k Q) (paired Q) := by
  refine ⟨measurable_pi_apply i,?_⟩
  simpa [links] using! Measure.pi_map_eval (fun _ : Fin k => paired Q) i
omit [NeZero n] in
lemma pair_left (j : Fin n) : (paired Q).map Prod.fst {j} = (n:ℝ≥0∞)⁻¹ := by
  rw [Measure.map_apply measurable_fst (measurableSet_singleton _),paired,
    Measure.smul_apply,Measure.finsetSum_apply]
  have h (i : Fin n) : (Q.row i).map (fun p => (i,p)) (Prod.fst ⁻¹' {j}) =
      if i = j then 1 else 0 := by
    rw [Measure.map_apply (by fun_prop) (measurable_fst (measurableSet_singleton _))]
    by_cases hi : i = j <;> simp [hi,Set.preimage]
  simp [h]

lemma joint_left (f : (Fin k → Fin n) → ℝ) :
    (∫ x, f (linksLeft x) ∂links k Q) = sampleAll f := by
  have hm : Measurable (linksLeft (n := n) (k := k)) := by unfold linksLeft; fun_prop
  rw [← integral_map hm.aemeasurable (Measurable.aestronglyMeasurable
    (measurable_of_finite f)),integral_fintype Integrable.of_finite]
  rw [sampleAll,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_mul]
  congr 1
  unfold Measure.real
  have he : (links k Q).map linksLeft =
      Measure.pi (fun _ : Fin k => (paired Q).map Prod.fst) :=
    Measure.pi_map_pi (f := fun _ => Prod.fst) (fun _ => measurable_fst.aemeasurable)
  simp [he,Measure.pi_singleton,pair_left]

def bill (p : Gas n) (z : Link n) := cost (label p z.1) z.2
omit [NeZero n] in
lemma bill_meas (p : Gas n) : Measurable (bill p) := by
  unfold bill cost label
  have hx : Measurable p.1 := measurable_of_finite _
  have hv : Measurable p.2 := measurable_of_finite _
  exact ((hx.comp measurable_fst).dist measurable_snd.fst).add
    ((hv.comp measurable_fst).dist measurable_snd.snd)
lemma bill_i (p : Gas n) : Integrable (bill p) (paired Q) := by
  have hm := bill_meas p
  unfold paired
  apply Integrable.smul_measure _ (by simp [NeZero.ne n])
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_map_measure hm.aestronglyMeasurable (Measurable.aemeasurable
    (show Measurable (fun y : Particle => (i,y)) by fun_prop))).mpr
      (Q.integrable (cost_integrable equilibrium_moment (label p i)) i)

omit [NeZero n] in
lemma bill_price (p : Gas n) : ∫ x, bill p x ∂paired Q = Q.price p := by
  have hm := bill_meas p
  have he (i : Fin n) : Integrable (bill p) ((Q.row i).map (fun y => (i,y))) :=
    (integrable_map_measure hm.aestronglyMeasurable (Measurable.aemeasurable
      (show Measurable (fun y : Particle => (i,y)) by fun_prop))).mpr
        (Q.integrable (cost_integrable equilibrium_moment (label p i)) i)
  rw [paired,integral_smul_measure,integral_finsetSum_measure (fun i _ => he i),
    smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,inv_mul_eq_div,Transport.price,avg]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    integral_map (Measurable.aemeasurable (by fun_prop)) hm.aestronglyMeasurable

end Gases.RingGas.Maxwell
