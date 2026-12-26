module

public import Gases.PerronBounds

@[expose] public section
/-! The Green operator on exponentially weighted sequences. The pointwise
difference estimate yields a convergent geometric majorant independent of
the output index after removing the weight. -/
noncomputable section
namespace Gases.Perron
open Real Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {η K L : ℝ} {F : ℕ → E → E} {A : ℕ → E →L[ℝ] E}
    {P Q : ℕ → ℕ → E →L[ℝ] E}

def corr (F : ℕ → E → E) (A : ℕ → E →L[ℝ] E) (P Q : ℕ → ℕ → E →L[ℝ] E)
    (η : ℝ) (w : ℕ →ᵇ E) (n : ℕ) := ∑' j, term F A P Q η w n j

namespace Bounds
variable (h : Bounds η K L F A P Q)
include h

lemma term_summable (w : ℕ →ᵇ E) (n : ℕ) : Summable (term F A P Q η w n) := by
  have H := h.term_sub w 0 n
  simp only [h.term_zero,sub_zero] at H
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (exp_pos _).le h.rate_lt).mul_left _) H

lemma corr_sub (w z : ℕ →ᵇ E) (n : ℕ) :
    ‖corr F A P Q η w n - corr F A P Q η z n‖ ≤
      decay η n * (factor η K L * max ‖w‖ ‖z‖ * ‖w-z‖) := by
  let c := decay η n * (bound η K L * max ‖w‖ ‖z‖ * ‖w-z‖)
  have hc := (summable_geometric_of_lt_one (exp_pos _).le h.rate_lt).mul_left c
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (h.term_sub w z n) hc
  rw [corr,corr,← (h.term_summable w n).tsum_sub (h.term_summable z n)]
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum (h.term_sub w z n) hc).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le h.rate_lt]
  unfold factor
  ring

lemma corr_bound (w : ℕ →ᵇ E) (n : ℕ) :
    ‖corr F A P Q η w n‖ ≤ decay η n * (factor η K L * ‖w‖^2) := by
  have hz : corr F A P Q η 0 n = 0 := by simp [corr,h.term_zero]
  have H := h.corr_sub w 0 n
  rw [hz,sub_zero,sub_zero,norm_zero,max_eq_left (norm_nonneg _),mul_assoc (factor η K L),← sq] at H
  exact H

lemma corr_succ (w : ℕ →ᵇ E) (n : ℕ) :
    corr F A P Q η w (n+1) = A n (corr F A P Q η w n) + residual F A η w n := by
  have he (j : ℕ) : term F A P Q η w (n+1) j =
      A n (term F A P Q η w n j) + (if j=n then residual F A η w n else 0) := by
    rw [term,term,h.kernel_jump]
    by_cases hj : j = n
    · subst j; rfl
    · simp only [hj,ite_false]
  unfold corr
  simp_rw [he]
  rw [Summable.tsum_add ((h.term_summable w n).mapL (A n))
      (hasSum_ite_eq n (residual F A η w n)).summable,
    (hasSum_ite_eq n (residual F A η w n)).tsum_eq,
    (A n).map_tsum (h.term_summable w n)]


lemma green_pt (a : E) (w : ℕ →ᵇ E) (n : ℕ) :
    ‖(decay η n)⁻¹ • (P n 0 a + corr F A P Q η w n)‖ ≤
      K * ‖a‖ + factor η K L * ‖w‖^2 := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (decay_pos η n)).le,
    inv_mul_le_iff₀ (decay_pos η n),mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h.initial n a) (h.corr_bound w n))

def green (h : Bounds η K L F A P Q) (a : E) (w : ℕ →ᵇ E) : ℕ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ continuous_of_discreteTopology _
    (h.green_pt a w)

lemma green_apply (a : E) (w : ℕ →ᵇ E) (n : ℕ) :
    h.green a w n = (decay η n)⁻¹ • (P n 0 a + corr F A P Q η w n) := rfl

lemma green_bound (a : E) (w : ℕ →ᵇ E) :
    ‖h.green a w‖ ≤ K * ‖a‖ + factor η K L * ‖w‖^2 :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (h.green_pt a w)

lemma green_sub (a : E) (w z : ℕ →ᵇ E) :
    ‖h.green a w - h.green a z‖ ≤ factor η K L * max ‖w‖ ‖z‖ * ‖w-z‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro n
  rw [BoundedContinuousFunction.sub_apply,h.green_apply,h.green_apply,← smul_sub,
    add_sub_add_left_eq_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (decay_pos η n)).le,
    inv_mul_le_iff₀ (decay_pos η n)]
  exact h.corr_sub w z n

lemma green_orbit {a : E} {w : ℕ →ᵇ E} (hw : h.green a w = w) (n : ℕ) :
    orbit η w n = P n 0 a + corr F A P Q η w n := by
  change decay η n • w n = _
  rw [← congrArg (fun z : ℕ →ᵇ E => z n) hw]
  exact smul_inv_smul₀ (decay_pos η n).ne' _

lemma green_motion {a : E} {w : ℕ →ᵇ E} (hw : h.green a w = w) (n : ℕ) :
    orbit η w (n+1) = F n (orbit η w n) := by
  rw [h.green_orbit hw,h.corr_succ,← h.p,← add_assoc,← map_add,← h.green_orbit hw,
    residual,add_sub_cancel]
end Bounds
end Gases.Perron
