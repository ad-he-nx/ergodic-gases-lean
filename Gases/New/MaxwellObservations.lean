module

public import Gases.Models

public import Gases.New.MaxwellProduct

@[expose] public section
/-! Any fixed number of ordered distinct labels. The target is now
the actual Maxwellian product measure on positions and velocities. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {n k : ℕ} [NeZero n] {B L : ℝ} (p : Gas n) (Q : Transport n equilibrium)

lemma Reads.cont {F : (Fin k → Particle) → ℝ} (h : Reads F B L) : Continuous F := by
  have hp := h.2.1
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L*(k*2),by positivity⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq]
  apply (h.2.2 x y).trans
  change _ ≤ L*((k:ℝ)*2)*dist x y
  rw [mul_assoc L, mul_assoc (k:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply le_trans (b := ∑ _ : Fin k, 2*dist x y)
  · apply Finset.sum_le_sum
    intro i _
    have hi := dist_le_pi_dist x y i
    rw [Prod.dist_eq] at hi
    rw [cost,two_mul (dist x y)]
    exact add_le_add (le_trans (le_max_left _ _) hi) (le_trans (le_max_right _ _) hi)
  simp

lemma bill_integral (i : Fin k) :
    ∫ x, bill p (x i) ∂links k Q = Q.price p := by
  have hp := pair_eval Q i
  rw [← integral_map hp.aemeasurable (by rw [hp.map_eq]; exact (bill_i Q p).aestronglyMeasurable),
    hp.map_eq,bill_price]

lemma sample_independent {F : (Fin k → Particle) → ℝ} (h : Reads F B L) :
    |sampleAll (observe F p) - ∫ y, F y ∂iid k| ≤ k * L * Q.price p := by
  have hm : Measurable (linksLeft (n := n) (k := k)) := by unfold linksLeft; fun_prop
  have hi : Integrable (fun x => observe F p (linksLeft x)) (links k Q) :=
    (integrable_const B).mono' (((measurable_of_finite (observe F p)).comp hm).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.1 _)
  have hj : Integrable (fun x => F (linksRight x)) (links k Q) :=
    (integrable_const B).mono' ((h.cont.measurable.comp (joint_right Q).measurable).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.1 _)
  have hr : (∫ x, F (linksRight x) ∂links k Q) = ∫ y, F y ∂iid k := by
    have H := joint_right (k:=k) Q
    rw [← integral_map H.aemeasurable h.cont.aestronglyMeasurable,H.map_eq]
  rw [← joint_left Q,← hr,← integral_sub hi hj,← Real.norm_eq_abs]
  have hu (i : Fin k) : Integrable (fun x => bill p (x i)) (links k Q) :=
    ((pair_eval Q i).integrable_comp (bill_i Q p).aestronglyMeasurable).mpr (bill_i Q p)
  apply (norm_integral_le_of_norm_le ((integrable_finsetSum _ (fun i _ => hu i)).const_mul L)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h.2.2 _ _)).trans_eq
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hu i)]
  simp [bill_integral]
  ring

theorem observations_maxwell (hkn : k ≤ n) {F : (Fin k → Particle) → ℝ}
    (h : Reads F B L) :
    |sampleDistinct (observe F p) - ∫ y, F y ∂iid k| ≤
      ((k:ℝ)*(k-1)/n)*B + k*L*wasserstein equilibrium p := by
  apply (abs_sub_le _ (sampleAll (observe F p)) _).trans
  refine add_le_add (sample_difference hkn _ (fun _ => h.1 _)) ?_
  by_cases hk : k = 0
  · simpa only [hk,Nat.cast_zero,zero_mul] using! sample_independent p
      (Classical.arbitrary (Transport n equilibrium)) h
  have hp := h.2.1
  have hl : 0 < (k:ℝ)*L := by positivity
  rw [mul_comm _ (wasserstein _ _),← div_le_iff₀ hl]
  apply le_ciInf
  intro Q
  rw [div_le_iff₀ hl,mul_comm (Q.price p)]
  exact sample_independent p Q h

end Gases.RingGas.Maxwell
