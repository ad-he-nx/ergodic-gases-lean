module

public import Gases.Models

public import Gases.New.MaxwellLLN
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section
/-! Primal first Wasserstein distance from an empirical measure to a
probability law. A coupling is disintegrated over a uniformly chosen label.
Each row has mass one and the row average is the prescribed target. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology
variable {n : ℕ} {μ : Measure Particle}

lemma cost_nonneg (x y : Particle) : 0 ≤ cost x y := add_nonneg dist_nonneg dist_nonneg
lemma cost_comm (x y : Particle) : cost x y = cost y x := by simp only [cost,dist_comm]
lemma cost_tri (x y z : Particle) : cost x z ≤ cost x y + cost y z := by
  unfold cost
  linarith [dist_triangle x.1 y.1 z.1,dist_triangle x.2 y.2 z.2]

lemma cost_cont : Continuous (fun z : Particle × Particle => cost z.1 z.2) := by
  unfold cost
  fun_prop

lemma angle_bound (x y : Angle) : dist x y ≤ π := by
  rw [dist_eq_norm]
  have h := AddCircle.norm_le_half_period (2*π) (x := x-y) (by positivity)
  rw [abs_of_pos (by positivity)] at h
  linarith

lemma cost_bound (x y : Particle) : cost x y ≤ π + |x.2| + |y.2| := by
  rw [cost,Real.dist_eq]
  linarith [angle_bound x.1 y.1,abs_sub x.2 y.2]

lemma equilibrium_moment : FirstMoment equilibrium := velocity_integrable.abs

lemma cost_integrable [IsFiniteMeasure μ] (hi : FirstMoment μ) (x : Particle) :
    Integrable (cost x) μ := by
  have hc : Continuous (cost x) := by unfold cost; fun_prop
  refine ((integrable_const (π+|x.2|)).add hi).mono' hc.aestronglyMeasurable ?_
  exact ae_of_all _ fun y => by rw [Real.norm_of_nonneg (cost_nonneg _ _)]; exact cost_bound _ _

instance (P : Transport n μ) (i : Fin n) : IsProbabilityMeasure (P.row i) := P.prob i

instance [IsProbabilityMeasure μ] : Nonempty (Transport n μ) := by
  refine ⟨fun _ => μ,fun _ => inferInstance,?_⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

lemma Transport.integrable (P : Transport n μ) {f : Particle → ℝ} (hf : Integrable f μ)
    (i : Fin n) : Integrable f (P.row i) := by
  have hh : Integrable f (∑ j, P.row j) := by
    rw [P.total]
    exact hf.smul_measure (by finiteness)
  exact (integrable_finsetSum_measure.mp hh) i (Finset.mem_univ _)

lemma Transport.integral (P : Transport n μ) {f : Particle → ℝ} (hf : Integrable f μ) :
    (∑ i, ∫ y, f y ∂P.row i) = n * ∫ y, f y ∂μ := by
  rw [←integral_finsetSum_measure (fun i _ => P.integrable hf i),P.total,integral_smul_measure,
    smul_eq_mul,ENNReal.toReal_natCast]

lemma Transport.nonneg (P : Transport n μ) (p : Gas n) : 0 ≤ P.price p :=
  div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg (cost_nonneg _)) (Nat.cast_nonneg _)

/- Costs use circular angle distance plus absolute velocity difference.
The initial label is uniform, including when several particles coincide. -/

lemma wasserstein_le (P : Transport n μ) (p : Gas n) : wasserstein μ p ≤ P.price p :=
  ciInf_le ⟨0,forall_mem_range.mpr fun Q => Q.nonneg p⟩ P

lemma wasserstein_nonneg [IsProbabilityMeasure μ] (p : Gas n) : 0 ≤ wasserstein μ p :=
  le_ciInf fun P => P.nonneg p

def gap (p q : Gas n) := avg fun i => cost (label p i) (label q i)

lemma gap_nonneg (p q : Gas n) : 0 ≤ gap p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => cost_nonneg _ _) (Nat.cast_nonneg _)

lemma gap_small (p q : Gas n) : gap p q ≤ 2 * dist p q := by
  have hd (i : Fin n) : cost (label p i) (label q i) ≤ 2 * dist p q := by
    have hu := dist_le_pi_dist p.1 q.1 i
    have hv := dist_le_pi_dist p.2 q.2 i
    change dist (p.1 i) (q.1 i) + dist (p.2 i) (q.2 i) ≤ _
    rw [Prod.dist_eq,two_mul (max _ _)]
    exact add_le_add (hu.trans (le_max_left _ _)) (hv.trans (le_max_right _ _))
  by_cases hn : n = 0
  · subst n
    simp [gap,avg,dist_nonneg]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [gap,avg,div_le_iff₀ hn']
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hd i).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

lemma price_tri [IsProbabilityMeasure μ] (hi : FirstMoment μ) (P : Transport n μ) (p q : Gas n) :
    P.price p ≤ gap p q + P.price q := by
  rw [Transport.price,Transport.price,gap,avg,avg,avg,←add_div,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  have hf := P.integrable (cost_integrable hi (label q i)) i
  have hg := P.integrable (cost_integrable hi (label p i)) i
  have h := integral_mono hg ((integrable_const (cost (label p i) (label q i))).add hf)
    (fun z => cost_tri (label p i) (label q i) z)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) hf] at h
  simpa using! h

lemma wasserstein_tri [IsProbabilityMeasure μ] (hi : FirstMoment μ) (p q : Gas n) :
    wasserstein μ p ≤ gap p q + wasserstein μ q := by
  rw [add_comm,← sub_le_iff_le_add]
  exact le_ciInf fun P => sub_le_iff_le_add.mpr
    ((wasserstein_le P p).trans ((price_tri hi P p q).trans_eq (add_comm _ _)))

lemma wasserstein_cont [IsProbabilityMeasure μ] (hi : FirstMoment μ) :
    Continuous (wasserstein (n := n) μ) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,abs_le,NNReal.coe_ofNat]
  have h := gap_small q p
  rw [dist_comm] at h
  exact ⟨by linarith [wasserstein_tri hi q p],
    by linarith [gap_small p q,wasserstein_tri hi p q]⟩

end Gases.RingGas.Maxwell
