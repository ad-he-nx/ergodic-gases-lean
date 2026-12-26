module

public import Gases.HolonomyLinear

@[expose] public section
/-! A uniform one-sided Lipschitz estimate for holonomy between transverse
sections. The stopping time is chosen using only the source transverse
pair. Exponential tracking of both orbits controls the other pair up to
that time. -/
noncomputable section
namespace Gases.Holonomy
open Real Set Filter Topology Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B ε L δ : ℝ} {T : E → E} {x x' y y' : E} {a : ℕ → ℝ}

lemma choose_delta (hb : 1 ≤ B) (he : 0 < ε) (hl : 0 < L) :
    ∃ δ > (0:ℝ), budget B ε L δ ≤ 1/(2*B) := by
  have hp := one_pos.trans_le hb
  have hq : 0 < 1-exp (-ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he))
  let D := 18 * B^3 * exp ε * L * (1-exp (-ε))⁻¹
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(1/(2*B))/D,by positivity,?_⟩
  rw [budget,mul_right_comm]
  change D * (1/(2*B)/D) ≤ _
  rw [mul_div_cancel₀ _ hD.ne']

namespace Control
variable (h : Control B ε L T x x' a)
include h

lemma near_bound (hb : 1 ≤ B) (he : 0 < ε) (hl : 0 < L) (hd : 0 < δ)
    (hs : budget B ε L δ ≤ 1/(2*B))
    {z z' : E} {n : ℕ} (hnear : Near T δ ε x z z' n) :
    ‖diffAt T z z' n - fderiv ℝ (T^[n]) x (z'-z)‖ ≤ a n * ‖z'-z‖ / (2*B) ∧
    ‖diffAt T z z' n‖ ≤ 2*B*a n*‖z'-z‖ := by
  have bp := one_pos.trans_le hb
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have H := h.error_bound bp he hl hd hnear fun j hj =>
      (ih j hj (fun i hi => hnear i (hi.trans hj))).2
    have hn := h.pos n
    have b : 1/(2*B) ≤ B := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have h₁ := H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs hn.le) (norm_nonneg _))
    have h₂ := H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hs.trans b) hn.le) (norm_nonneg _))
    constructor
    · refine h₁.trans_eq ?_
      ring
    · have h₃ := norm_sub_norm_le (diffAt T z z' n) (fderiv ℝ (T^[n]) x (z'-z))
      linarith [h.growth_initial n (z'-z)]

lemma transverse_bound (hb : 1 ≤ B) (he : 0 < ε) (hl : 0 < L) (hd : 0 < δ)
    (hs : budget B ε L δ ≤ 1/(2*B)) {n : ℕ}
    (hnear : Near T δ ε x x x' n) :
    a n * ‖x'-x‖ / (2*B) ≤ ‖diffAt T x x' n‖ := by
  have H := (h.near_bound hb he hl hd hs hnear).1
  have he' := norm_sub_norm_le (fderiv ℝ (T^[n]) x (x'-x)) (diffAt T x x' n)
  rw [norm_sub_rev (fderiv ℝ (T^[n]) x (x'-x))] at he'
  have H' := h.transverse n
  rw [show a n * ‖x'-x‖ / B = 2 * (a n * ‖x'-x‖ / (2*B)) by ring] at H'
  linarith

end Control

omit [NormedSpace ℝ E] in
lemma source_near (hd : 0 < δ) {n : ℕ}
    (hn : ∀ j < n, ‖diffAt T x x' j‖ < 8 * δ * exp (-2*ε*j)) :
    Near T δ ε x x x' n := by
  intro j hj
  rw [show diffAt T x x j = 0 from sub_self _,norm_zero,max_eq_left (norm_nonneg _)]
  linarith [hn j hj,mul_pos hd (exp_pos (-2*ε*j))]

omit [NormedSpace ℝ E] in
lemma Tracks.weaken (he : 0 < ε) (hd : 0 < δ) (h : Tracks T δ ε x y) (n : ℕ) :
    ‖diffAt T x y n‖ ≤ δ * exp (-2*ε*n) := by
  refine (h n).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hd.le)
  linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n)]

omit [NormedSpace ℝ E] in
lemma target_near (he : 0 < ε) (hd : 0 < δ) (hy : Tracks T δ ε x y)
    (hy' : Tracks T δ ε x' y') {n : ℕ}
    (hn : ∀ j < n, ‖diffAt T x x' j‖ < 8 * δ * exp (-2*ε*j)) :
    Near T δ ε x y y' n := by
  intro j hj
  have H : ‖diffAt T x y' j‖ ≤ ‖diffAt T x' y' j‖ + ‖diffAt T x x' j‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  apply max_le
  · linarith [hy'.weaken he hd j,hn j hj]
  · linarith [hy.weaken he hd j,mul_pos hd (exp_pos (-2*ε*j))]

omit [NormedSpace ℝ E] in
lemma crossing_pair (he : 0 < ε) (hd : 0 < δ) (hy : Tracks T δ ε x y)
    (hy' : Tracks T δ ε x' y') {n : ℕ}
    (hn : 8 * δ * exp (-2*ε*n) ≤ ‖diffAt T x x' n‖) :
    ‖diffAt T x x' n‖ ≤ 2 * ‖diffAt T y y' n‖ := by
  have H : ‖diffAt T x x' n‖ ≤ ‖diffAt T x' y' n‖ + ‖diffAt T x y' n‖ := by
    unfold diffAt
    rw [norm_sub_rev (T^[n] y') (T^[n] x')]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have K : ‖diffAt T x y' n‖ ≤ ‖diffAt T y y' n‖ + ‖diffAt T x y n‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith [hy.weaken he hd n,hy'.weaken he hd n,norm_nonneg (diffAt T y y' n)]

namespace Control
variable (h : Control B ε L T x x' a)
include h

lemma crossing (hb : 1 ≤ B) (he : 0 < ε) (hl : 0 < L) (hd : 0 < δ)
    (hs : budget B ε L δ ≤ 1/(2*B)) (hx : x' ≠ x) :
    ∃ n : ℕ, 8 * δ * exp (-2*ε*n) ≤ ‖diffAt T x x' n‖ := by
  by_contra! hno
  have bp := one_pos.trans_le hb
  have hpos : 0 < ‖x'-x‖ / (2*B^2) := div_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) (by positivity)
  have lim : Tendsto (fun n : ℕ => 8*δ*exp (-2*ε*n)) atTop (𝓝 0) := by
    simpa only [mul_zero,neg_mul,Function.comp_def] using!
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2*ε))).const_mul (8*δ)
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds hpos)).exists
  have H := h.transverse_bound hb he hl hd hs (source_near hd (n := n) (fun j _ => hno j))
  have A := h.scale n 0 (Nat.zero_le _)
  rw [h.start,Nat.cast_zero,mul_zero,exp_zero,mul_one] at A
  refine (not_le_of_gt hn) ?_
  refine le_trans ?_ (H.trans (hno n).le)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have E := mul_le_mul_of_nonneg_right A (show 0 ≤ 2*B*‖x'-x‖ by positivity)
  linarith

end Control

theorem estimate (hb : 1 ≤ B) (he : 0 < ε) (hl : 0 < L) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ (T : E → E) (x x' y y' : E) (a : ℕ → ℝ),
      Control B ε L T x x' a → Tracks T δ ε x y → Tracks T δ ε x' y' →
        ‖x-x'‖ ≤ C * ‖y-y'‖ := by
  classical
  obtain ⟨δ,hd,hs⟩ := choose_delta hb he hl
  have bp := one_pos.trans_le hb
  refine ⟨δ,hd,8*B^2,by positivity,?_⟩
  intro T x x' y y' a h hy hy'
  rw [norm_sub_rev x x',norm_sub_rev y y']
  by_cases hx : x' = x
  · rw [hx,sub_self,norm_zero]
    positivity
  have hex := h.crossing hb he hl hd hs hx
  let n := Nat.find hex
  have hn : ∀ j < n, ‖diffAt T x x' j‖ < 8 * δ * exp (-2*ε*j) :=
    fun j hj => lt_of_not_ge (Nat.find_min hex hj)
  have f := h.transverse_bound hb he hl hd hs (source_near hd hn)
  have g := (h.near_bound hb he hl hd hs (target_near he hd hy hy' hn)).2
  have k := crossing_pair he hd hy hy' (Nat.find_spec hex)
  change ‖diffAt T x x' n‖ ≤ 2 * ‖diffAt T y y' n‖ at k
  have e := (div_le_iff₀ (by positivity : 0 < 2*B)).mp
    (f.trans (k.trans (mul_le_mul_of_nonneg_left g (by norm_num))))
  apply (mul_le_mul_iff_right₀ (h.pos n)).mp
  linarith

end Gases.Holonomy
