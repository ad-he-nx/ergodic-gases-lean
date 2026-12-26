module

public import Gases.New.RingWasserstein
public import Gases.New.RingDecay

@[expose] public section
/-! Any Lipschitz observation is controlled by the empirical coupling
bound. Applications include the two forced modes. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
variable {n m : ℕ} [NeZero n] [NeZero m] {κ : ℝ}


lemma empirical_test (p : Gas n) (q : Gas m) (g : Fin n → ℝ) (h : Fin m → ℝ)
    {K₀ : ℝ} (hk : 0 < K₀) (test : ∀ i j,
      |g i - h j| ≤ K₀ * (dist (p.1 i) (q.1 j) + |p.2 i - q.2 j|)) :
    |(n:ℝ)⁻¹ * ∑ i, g i - (m:ℝ)⁻¹ * ∑ j, h j| ≤ K₀ * W₁ p q := by
  rw [mul_comm K₀,← div_le_iff₀ hk]
  refine le_ciInf fun P => (div_le_iff₀ hk).mpr ?_
  rw [←P.left,←P.right,Plan.avg,Plan.avg,←Finset.sum_sub_distrib,
    Plan.cost,Plan.avg,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro e he
  rw [←mul_sub,abs_mul,abs_of_nonneg (P.pos e),mul_assoc,mul_comm _ K₀]
  exact mul_le_mul_of_nonneg_left (test _ _) (P.pos e)

lemma mode_W₁ (p : Gas n) (q : Gas m) {k : ℕ} (hk : 0 < k) (θ : ℝ) :
    |observable p k θ - observable q k θ| ≤ k * W₁ p q := by
  unfold observable mode
  apply empirical_test p q _ _ (by positivity)
  intro i j
  obtain ⟨r,hr,hd⟩ := optimal_difference (p.1 i) (q.1 j)
  let a := lift p.1 i
  let b := lift q.1 j
  have ea : (a : Angle) = p.1 i := congrFun (wrap_lift p.1) i
  have eb : (b : Angle) = q.1 j := congrFun (wrap_lift q.1) j
  have eq : cos (k*a + θ) = cos (k*(b+r)+θ) := by
    apply (trig_eq _).2
    rw [← nsmul_eq_mul,← nsmul_eq_mul,AddCircle.coe_add,AddCircle.coe_add,
      AddCircle.coe_nsmul,AddCircle.coe_nsmul,AddCircle.coe_add,ea,eb,hr,add_sub_cancel]
  change |cos (k*a+θ) - cos (k*b+θ)| ≤ _
  rw [eq]
  apply (abs_cos_sub_cos_le _ _).trans
  rw [add_sub_add_right_eq_sub,←mul_sub,add_sub_cancel_left,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg k),hd]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (Nat.cast_nonneg _)

end Gases.RingGas
