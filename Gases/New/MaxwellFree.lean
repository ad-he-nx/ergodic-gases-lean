module

public import Gases.New.MaxwellTerminal

@[expose] public section
/-! Free comparison with the Maxwellian at every time through the
cube-root window, uniformly over normalized Lipschitz tests. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε : ℝ} {n m : ℕ}

def test (p : Gas n) (F : Probe) := (n:ℝ)⁻¹ * ∑ i, F.eval (p.1 i,p.2 i)
def Control (p : Gas n) (d : ℝ) : Prop := ∀ F, |test p F - target F| ≤ d

lemma target_bound (F : Probe) : |target F| ≤ 6 := by
  have H := norm_integral_le_of_norm_le (f := F.eval) (μ := equilibrium)
    ((integrable_const 5).add velocity_sq_integrable)
    (ae_of_all _ fun p => show ‖F.eval p‖ ≤ 5+p.2^2 from by
      rw [Real.norm_eq_abs]; nlinarith [F.bound p.1 p.2,sq_nonneg (|p.2|-1/2),sq_abs p.2])
  have he : (∫ p : Particle, p.2 ^ 2 ∂equilibrium) = 1 := by
    rw [equilibrium,integral_prod _ velocity_sq_integrable]; simp [normal_second]
  simp only [Pi.add_apply,Real.norm_eq_abs,integral_add (integrable_const _) velocity_sq_integrable,
    integral_const,probReal_univ,one_smul,he] at H
  unfold target; linarith

lemma Control.mono {p : Gas n} {d d' : ℝ} (h : Control p d) (he : d ≤ d') : Control p d' :=
  fun F => (h F).trans he

lemma Control.near [NeZero n] [NeZero m] {p : Gas n} {q : Gas m} {d b : ℝ}
    (h : Control p d) (he : W₁ q p ≤ b) : Control q (b+d) := by
  intro F
  apply (abs_sub_le _ (test p F) _).trans
  refine add_le_add (le_trans ?_ he) (h F)
  simpa only [one_mul,test] using! empirical_test q p
    (fun i => F.eval (q.1 i,q.2 i)) (fun j => F.eval (p.1 j,p.2 j))
    one_pos (fun i j => by simpa [cost,Real.dist_eq] using! F.lip (q.1 i,q.2 i) (p.1 j,p.2 j))

lemma freeControl (hr : 100000 ≤ r) (hε : 0 < ε) (hε' : ε ≤ 1/2) (hn : (n:ℝ)=r^12)
    {z : State n} (hz : ∀ F t, |score z F t - rawGoal r ε F t| ≤ 500*r^11)
    {t : ℝ} (ht : t ∈ Icc 0 (horizon r)) :
    Control (cover (free z t)) (1200/r+136/(1+t)) := by
  intro F
  have hh : 0 < r := by linarith
  have ht' := ht.1
  have H := response_lattice F t (above hr) ht (tilt_le hε hε')
  have hj : |rawGoal r ε F t - budget r*target F| ≤ r^12*(100/r+136/(1+t)) := by
    rw [rawGoal,← mul_sub,abs_mul,abs_of_nonneg (budget_pos hr)]
    exact mul_le_mul (budget_le (above hr)) H (abs_nonneg _) (by positivity)
  have he : |budget r*target F-r^12*target F| ≤ 600*r^11 := by
    rw [budget,sub_mul,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 100*r^11)]
    apply (mul_le_mul_of_nonneg_left (target_bound F) (by positivity : 0 ≤ 100*r^11)).trans_eq
    ring
  change |(n:ℝ)⁻¹*score z F t - target F| ≤ _
  rw [hn,inv_mul_eq_div,div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < r^12),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 500*r^11 + (r^12*(100/r+136/(1+t)) + 600*r^11) :=
      (abs_sub_le _ (rawGoal r ε F t) _).trans
        (add_le_add (hz _ _) ((abs_sub_le _ (budget r*target F) _).trans (add_le_add hj he)))
    _ = _ := by field_simp; ring

end Gases.RingGas.Maxwell
