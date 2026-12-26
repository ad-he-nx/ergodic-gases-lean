module

public import Gases.New.MaxwellFree

@[expose] public section
/-! Composition of a finite label plan with a row disintegration of a
target probability. This gives the needed primal triangle inequality. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {n m : ℕ} [NeZero n] [NeZero m] {μ : Measure Particle}
variable (P : Plan n m) (Q : Transport m μ)

def splice (i : Fin n) : Measure Particle :=
  ∑ j : Fin m, ENNReal.ofReal ((n:ℝ)*P.w (i,j)) • Q.row j
omit [NeZero m] in
lemma splice_prob (i : Fin n) : IsProbabilityMeasure (splice P Q i) := by
  constructor
  rw [splice,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (P.pos _)),
    ←Finset.mul_sum,P.row,mul_inv_cancel₀ (size_pos n).ne',ENNReal.ofReal_one]

omit [NeZero n] in
lemma splice_total : ∑ i, splice P Q i = (n:ℝ≥0∞) • μ := by
  unfold splice
  rw [Finset.sum_comm]
  have H (j : Fin m) :
      ∑ i, ENNReal.ofReal ((n:ℝ)*P.w (i,j)) • Q.row j =
        ENNReal.ofReal ((n:ℝ)*(m:ℝ)⁻¹) • Q.row j := by
    rw [←Finset.sum_smul,← ENNReal.ofReal_sum_of_nonneg
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (P.pos _)),←Finset.mul_sum,P.col]
  simp_rw [H]
  rw [← Finset.smul_sum,Q.total,smul_smul,← ENNReal.ofReal_natCast m,
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel_right₀ (size_pos m).ne',
    ENNReal.ofReal_natCast]

def glue : Transport n μ := ⟨splice P Q,splice_prob P Q,splice_total P Q⟩

lemma splice_price {f : Particle → ℝ} (hf : Integrable f μ) (i : Fin n) :
    (∫ y, f y ∂(glue P Q).row i) =
      (n:ℝ) * ∑ j, P.w (i,j) * ∫ y, f y ∂Q.row j := by
  change (∫ y, f y ∂splice P Q i) = _
  rw [splice,integral_finsetSum_measure (fun j _ =>
    (Q.integrable hf j).smul_measure (by finiteness)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal
      (mul_nonneg (Nat.cast_nonneg _) (P.pos _)),mul_assoc]

lemma glue_price [IsProbabilityMeasure μ] (hi : FirstMoment μ) (p : Gas n) (q : Gas m) :
    (glue P Q).price p ≤ P.cost p q + Q.price q := by
  have he : (glue P Q).price p =
      P.avg (fun e => ∫ y, cost (label p e.1) y ∂Q.row e.2) := by
    rw [Transport.price,avg,Plan.avg,Fintype.sum_prod_type]
    simp_rw [splice_price P Q (cost_integrable hi _)]
    rw [←Finset.mul_sum,mul_div_cancel_left₀ _ (size_pos n).ne']
  have hu (e : Edge n m) :
      (∫ y, cost (label p e.1) y ∂Q.row e.2) ≤
        (dist (p.1 e.1) (q.1 e.2) + |p.2 e.1-q.2 e.2|) +
          ∫ y, cost (label q e.2) y ∂Q.row e.2 := by
    have hc := integrable_const (μ := Q.row e.2) (cost (label p e.1) (label q e.2))
    have hg := Q.integrable (cost_integrable hi (label q e.2)) e.2
    have H := integral_mono (Q.integrable (cost_integrable hi (label p e.1)) e.2)
      (hc.add hg) (fun y => cost_tri (label p e.1) (label q e.2) y)
    rw [integral_add' hc hg,integral_const,probReal_univ,one_smul] at H
    simpa only [cost,label,Real.dist_eq] using! H
  rw [he]
  apply (P.mono hu).trans_eq
  rw [P.map_add,P.right (fun j => ∫ y, cost (label q j) y ∂Q.row j),Transport.price,avg,
    inv_mul_eq_div]
  rfl

end Gases.RingGas.Maxwell
