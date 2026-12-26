module

public import Gases.Perron

@[expose] public section
/-! Quantitative dependence of stable trajectories on the parameter.
The difference of initial displacements is tangent to the linear map,
uniformly for two parameters tending to zero. -/
noncomputable section
namespace Gases.Perron
open Real Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Family (η r C : ℝ) (F : ℕ → E → E) (J : E →L[ℝ] E)
    (u : E → ℕ → E) : Prop where
  rate : 0 < η
  radius : 0 < r
  constant : 0 < C
  origin : ∀ n, u 0 n = 0
  motion : ∀ a, ‖a‖ ≤ r → ∀ n, u a (n+1) = F n (u a n)
  estimate : ∀ a b, ‖a‖ ≤ r → ‖b‖ ≤ r → ∀ n,
    ‖u a n - u b n‖ ≤ C * exp (-2*η*n) * ‖a-b‖
  tangent : ∀ a b, ‖a‖ ≤ r → ‖b‖ ≤ r →
    ‖(u a 0 - u b 0) - J (a-b)‖ ≤ C * max ‖a‖ ‖b‖ * ‖a-b‖

namespace Bounds
variable [CompleteSpace E] {η K L : ℝ} {F : ℕ → E → E} {A : ℕ → E →L[ℝ] E}
    {P Q : ℕ → ℕ → E →L[ℝ] E} (h : Bounds η K L F A P Q)
include h

lemma green_param (a b : E) (w : ℕ →ᵇ E) :
    ‖h.green a w - h.green b w‖ ≤ K * ‖a-b‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro n
  rw [BoundedContinuousFunction.sub_apply,h.green_apply,h.green_apply,← smul_sub,
    add_sub_add_right_eq_sub,← map_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (decay_pos η n)).le,
    inv_mul_le_iff₀ (decay_pos η n)]
  exact h.initial n _

lemma green_pair {a b : E} {w z : ℕ →ᵇ E}
    (hw : h.green a w = w) (hz : h.green b z = z)
    (hs : factor η K L * max ‖w‖ ‖z‖ ≤ 1/2) :
    ‖w-z‖ ≤ 2*K*‖a-b‖ := by
  have H := norm_sub_le_norm_sub_add_norm_sub (h.green a w) (h.green a z) (h.green b z)
  have he := (h.green_sub a w z).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have J := H.trans (add_le_add he (h.green_param a b z))
  rw [hw,hz] at J
  linarith

lemma green_tangent {a b : E} {w z : ℕ →ᵇ E}
    (hw : h.green a w = w) (hz : h.green b z = z)
    (ha : ‖w‖ ≤ 2*K*‖a‖) (hb : ‖z‖ ≤ 2*K*‖b‖)
    (hl : ‖w-z‖ ≤ 2*K*‖a-b‖) :
    ‖(orbit η w 0 - orbit η z 0) - P 0 0 (a-b)‖ ≤
      factor η K L * (2*K)^2 * max ‖a‖ ‖b‖ * ‖a-b‖ := by
  rw [h.green_orbit hw,h.green_orbit hz,map_sub,add_sub_add_comm,add_sub_cancel_left]
  have H := h.corr_sub w z 0
  rw [decay,Nat.cast_zero,mul_zero,exp_zero,one_mul] at H
  have hk := h.k
  have hf := h.factor_pos
  have hm : max ‖w‖ ‖z‖ ≤ 2*K*max ‖a‖ ‖b‖ :=
    max_le (ha.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
      (hb.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  refine H.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hm hf.le) hl (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

lemma green_family :
    ∃ (r : ℝ) (w : E → ℕ →ᵇ E), 0 < r ∧
      (∀ a, ‖a‖ ≤ r → ‖w a‖ ≤ 2*K*‖a‖ ∧ h.green a (w a) = w a) ∧
      (∀ a b, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖w a-w b‖ ≤ 2*K*‖a-b‖) := by
  have hk := h.k
  have hf := h.factor_pos
  let r := (1/2)/(factor η K L * (2*K))
  have H (a : E) (ha : ‖a‖ ≤ r) : factor η K L * (2*K*‖a‖) ≤ 1/2 := by
    have he := (le_div_iff₀ (by positivity : 0 < factor η K L * (2*K))).mp ha
    linarith
  have ex (a : E) : ∃ w : ℕ →ᵇ E, ‖a‖ ≤ r → ‖w‖ ≤ 2*K*‖a‖ ∧ h.green a w = w := by
    by_cases ha : ‖a‖ ≤ r
    · obtain ⟨w,hw⟩ := h.green_fixed a (H a ha)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h => False.elim (ha h)⟩
  let w (a : E) := (ex a).choose
  have hw (a : E) := (ex a).choose_spec
  refine ⟨r,w,by unfold r; positivity,hw,?_⟩
  intro a b ha hb
  refine h.green_pair (hw a ha).2 (hw b hb).2 ?_
  rw [mul_max_of_nonneg _ _ hf.le]
  exact max_le ((mul_le_mul_of_nonneg_left (hw a ha).1 hf.le).trans (H a ha))
    ((mul_le_mul_of_nonneg_left (hw b hb).1 hf.le).trans (H b hb))


theorem exists_family :
    ∃ (r C : ℝ) (u : E → ℕ → E), Family η r C F (P 0 0) u := by
  obtain ⟨r,w,hr,hw,hl⟩ := h.green_family
  let C := max (2*K) (factor η K L * (2*K)^2)
  have hk := h.k
  refine ⟨r,C,fun a => orbit η (w a),h.eta,hr,lt_max_of_lt_left (by positivity),?_,?_,?_,?_⟩
  · intro n
    have H := (hw 0 (by simpa using! hr.le)).1
    rw [norm_zero,mul_zero] at H
    have hz := norm_eq_zero.mp (le_antisymm H (norm_nonneg _))
    simp [orbit,hz]
  · intro a ha
    exact h.green_motion (hw a ha).2
  · intro a b ha hb n
    rw [orbit_sub]
    refine (orbit_norm η (w a-w b) n).trans ?_
    have hC : 2*K ≤ C := le_max_left _ _
    rw [mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hl a b ha hb).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))) (decay_pos η n).le
  · intro a b ha hb
    have H := h.green_tangent (hw a ha).2 (hw b hb).2 (hw a ha).1 (hw b hb).1 (hl a b ha hb)
    have hC : factor η K L * (2*K)^2 ≤ C := le_max_right _ _
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
      (norm_nonneg _))

end Bounds
end Gases.Perron
