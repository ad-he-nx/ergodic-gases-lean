module

public import Gases.PerronFamily

@[expose] public section
/-! The derivative of the Lyapunov–Perron equation. A second contraction
solves the linearized equation along a small orbit. Taylor's inequality
then gives a quadratic approximation to the parameter dependence. -/
noncomputable section
namespace Gases.Perron
open Real Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η K L : ℝ} {F : ℕ → E → E} {A : ℕ → E →L[ℝ] E}
    {P Q : ℕ → ℕ → E →L[ℝ] E}

def weighted (P Q : ℕ → ℕ → E →L[ℝ] E) (f : ℕ → E) (n j : ℕ) :=
  kernel P Q n j (f j)

def Adaptive (η L : ℝ) (w : ℕ →ᵇ E) (D : ℕ → E →L[ℝ] E) :=
  ∀ j v, ‖D j v‖ ≤ L * ‖orbit η w j‖ * ‖v‖

def Linearizes (η L : ℝ) (F : ℕ → E → E) (A : ℕ → E →L[ℝ] E)
    (w : ℕ →ᵇ E) (D : ℕ → E →L[ℝ] E) :=
  Adaptive η L w D ∧ ∀ (z : ℕ →ᵇ E) j,
    ‖residual F A η z j - residual F A η w j - D j (orbit η (z-w) j)‖ ≤
      L * ‖orbit η (z-w) j‖^2

namespace Bounds
variable (h : Bounds η K L F A P Q)
include h

lemma weighted_bound {M : ℝ} {f : ℕ → E}
    (hf : ∀ j, ‖f j‖ ≤ L * (decay η j)^2 * M) (n j : ℕ) :
    ‖weighted P Q f n j‖ ≤ (decay η n * (bound η K L * M)) * exp (-η)^j := by
  refine (h.kernel_bound n j _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hf j) (mul_pos h.k (exp_pos _)).le).trans_eq ?_
  have he : exp (3*η - 2*η*n + 3*η*j) * decay η j * decay η j =
      decay η n * exp (3*η) * exp (-η)^j := by
    unfold decay
    rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  unfold bound
  linear_combination K * L * M * he

variable [CompleteSpace E]

lemma weighted_sum {M : ℝ} {f : ℕ → E}
    (hf : ∀ j, ‖f j‖ ≤ L * (decay η j)^2 * M) (n : ℕ) :
    Summable (weighted P Q f n) ∧
    ‖∑' j, weighted P Q f n j‖ ≤ decay η n * (factor η K L * M) := by
  have hc := (summable_geometric_of_lt_one (exp_pos _).le h.rate_lt).mul_left
    (decay η n * (bound η K L * M))
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (h.weighted_bound hf n) hc
  refine ⟨Summable.of_norm_bounded hc (h.weighted_bound hf n),?_⟩
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum
    (h.weighted_bound hf n) hc).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le h.rate_lt]
  unfold factor
  ring

variable {w : ℕ →ᵇ E} {D : ℕ → E →L[ℝ] E}

lemma linear_sum (hd : Adaptive η L w D) (z : ℕ →ᵇ E) (n : ℕ) :
    Summable (weighted P Q (fun j => D j (orbit η z j)) n) ∧
    ‖∑' j, weighted P Q (fun j => D j (orbit η z j)) n j‖ ≤
      decay η n * (factor η K L * (‖w‖ * ‖z‖)) := by
  apply h.weighted_sum
  intro j
  have he := decay_pos η j
  have hl := h.l
  refine (hd j (orbit η z j)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (orbit_norm η w j) hl.le)
    (orbit_norm η z j) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

lemma linear_point (hd : Adaptive η L w D) (a : E) (z : ℕ →ᵇ E) (n : ℕ) :
    ‖(decay η n)⁻¹ • (P n 0 a + ∑' j, weighted P Q (fun i => D i (orbit η z i)) n j)‖ ≤
      K * ‖a‖ + factor η K L * (‖w‖*‖z‖) := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (decay_pos η n)).le,
    inv_mul_le_iff₀ (decay_pos η n),mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h.initial n a) (h.linear_sum hd z n).2)

def linearGreen (h : Bounds η K L F A P Q) (hd : Adaptive η L w D) (a : E) (z : ℕ →ᵇ E) :
    ℕ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ continuous_of_discreteTopology _
    (h.linear_point hd a z)

lemma linearGreen_apply (hd : Adaptive η L w D) (a : E) (z : ℕ →ᵇ E) (n : ℕ) :
    h.linearGreen hd a z n = (decay η n)⁻¹ •
      (P n 0 a + ∑' j, weighted P Q (fun i => D i (orbit η z i)) n j) := rfl

lemma linearGreen_sub (hd : Adaptive η L w D) (a : E) (z z' : ℕ →ᵇ E) :
    ‖h.linearGreen hd a z - h.linearGreen hd a z'‖ ≤ factor η K L * ‖w‖ * ‖z-z'‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro n
  rw [BoundedContinuousFunction.sub_apply,h.linearGreen_apply,h.linearGreen_apply,
    ← smul_sub,add_sub_add_left_eq_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (decay_pos η n)).le,
    inv_mul_le_iff₀ (decay_pos η n),← (h.linear_sum hd z n).1.tsum_sub (h.linear_sum hd z' n).1,
    mul_assoc (factor η K L)]
  simp only [weighted,← map_sub,orbit_sub]
  exact (h.linear_sum hd (z-z') n).2

lemma linear_fixed (hd : Adaptive η L w D) (hs : factor η K L * ‖w‖ ≤ 1/2) (a : E) :
    ∃ z : ℕ →ᵇ E, ∀ n : ℕ, orbit η z n =
      P n 0 a + ∑' j, weighted P Q (fun i => D i (orbit η z i)) n j := by
  have hc : ContractingWith (1/2 : ℝ≥0) (h.linearGreen hd a) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    simpa using! (h.linearGreen_sub hd a z z').trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  let z := ContractingWith.fixedPoint _ hc
  have hz : h.linearGreen hd a z = z := hc.fixedPoint_isFixedPt
  refine ⟨z,fun n => ?_⟩
  change decay η n • z n = _
  rw [← congrArg (fun u : ℕ →ᵇ E => u n) hz]
  exact smul_inv_smul₀ (decay_pos η n).ne' _

end Bounds
end Gases.Perron
