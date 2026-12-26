module

public import Gases.PerronVariation

@[expose] public section
/-! Quadratic error of the linearized solution. -/
noncomputable section
namespace Gases.Perron
open Real Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η K L : ℝ} {F : ℕ → E → E} {A : ℕ → E →L[ℝ] E}
    {P Q : ℕ → ℕ → E →L[ℝ] E} {w : ℕ →ᵇ E} {D : ℕ → E →L[ℝ] E}

def perturb (F : ℕ → E → E) (A D : ℕ → E →L[ℝ] E) (η : ℝ)
    (w w' z : ℕ →ᵇ E) (t : ℝ) (j : ℕ) :=
  residual F A η w' j - residual F A η w j - t • D j (orbit η z j)

lemma orbit_smul (η : ℝ) (t : ℝ) (z : ℕ →ᵇ E) (j : ℕ) :
    orbit η (t • z) j = t • orbit η z j := by
  simp only [orbit,BoundedContinuousFunction.smul_apply,smul_comm (decay η j) t]

lemma perturb_bound (hl : 0 < L) (hd : Linearizes η L F A w D)
    (w' z : ℕ →ᵇ E) (t : ℝ) (j : ℕ) :
    ‖perturb F A D η w w' z t j‖ ≤ L * (decay η j)^2 *
      (‖w'-w‖^2 + ‖w‖ * ‖w'-w-t • z‖) := by
  let f := residual F A η w' j - residual F A η w j
  have E := norm_sub_le_norm_sub_add_norm_sub f (D j (orbit η (w'-w) j))
    (t • D j (orbit η z j))
  rw [← map_smul,← map_sub,← orbit_smul,orbit_sub,orbit_smul,map_smul] at E
  have h₁ := hd.2 w' j
  have h₂ := hd.1 j (orbit η (w'-w-t • z) j)
  have he := decay_pos η j
  have H := h₁.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (orbit_norm η (w'-w) j) 2) hl.le)
  have J := h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (orbit_norm η w j) hl.le) (orbit_norm η (w'-w-t • z) j) (norm_nonneg _) (by positivity))
  refine E.trans ((add_le_add H J).trans_eq ?_)
  ring

namespace Bounds
variable [CompleteSpace E] (h : Bounds η K L F A P Q)
include h

lemma perturb_eq (hd : Adaptive η L w D) {w' z : ℕ →ᵇ E} {s t : ℝ} {a : E}
    (hw : h.green (t • a) w = w) (hw' : h.green (s • a) w' = w')
    (hz : ∀ n : ℕ, orbit η z n =
      P n 0 a + ∑' j, weighted P Q (fun i => D i (orbit η z i)) n j) (n : ℕ) :
    orbit η (w'-w-(s-t) • z) n = ∑' j, weighted P Q
      (perturb F A D η w w' z (s-t)) n j := by
  rw [← orbit_sub,← orbit_sub,orbit_smul,h.green_orbit hw',h.green_orbit hw,hz,
    add_sub_add_comm,← map_sub,← sub_smul,map_smul,smul_add,add_sub_add_left_eq_sub]
  rw [corr,corr,← (h.term_summable w' n).tsum_sub (h.term_summable w n),
    ← (h.linear_sum hd z n).1.tsum_const_smul,← ((h.term_summable w' n).sub (h.term_summable w n)).tsum_sub
      ((h.linear_sum hd z n).1.const_smul (s-t))]
  exact tsum_congr fun j => by simp only [weighted,perturb,term,map_sub,map_smul]

lemma quadratic (hd : Linearizes η L F A w D) (hs : factor η K L * ‖w‖ ≤ 1/2)
    {w' z : ℕ →ᵇ E} {s t : ℝ} {a : E}
    (hw : h.green (t • a) w = w) (hw' : h.green (s • a) w' = w')
    (hz : ∀ n : ℕ, orbit η z n =
      P n 0 a + ∑' j, weighted P Q (fun i => D i (orbit η z i)) n j) :
    ‖w'-w-(s-t) • z‖ ≤ 2 * factor η K L * ‖w'-w‖^2 := by
  let Z := w'-w-(s-t) • z
  have H : ‖Z‖ ≤ factor η K L * (‖w'-w‖^2 + ‖w‖ * ‖Z‖) := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro n
    apply (mul_le_mul_iff_right₀ (decay_pos η n)).mp
    rw [← Real.norm_of_nonneg (decay_pos η n).le,← norm_smul,
      Real.norm_of_nonneg (decay_pos η n).le]
    change ‖orbit η (w'-w-(s-t) • z) n‖ ≤ _
    rw [h.perturb_eq hd.1 hw hw' hz]
    exact (h.weighted_sum (perturb_bound h.l hd w' z (s-t)) n).2
  change ‖Z‖ ≤ _
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg Z)]

end Bounds
end Gases.Perron
