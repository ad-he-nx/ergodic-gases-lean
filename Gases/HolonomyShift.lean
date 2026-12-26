module

public import Gases.HolonomyFlow

@[expose] public section
/-! Tracking orbits allowing different origins of time. A transverse
lower bound modulo the flow direction absorbs the displacement caused by
the time offset. -/
noncomputable section
namespace Gases.Surface
open ODE Real Set Metric Filter Topology Function Holonomy
open scoped NNReal ContDiff

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
    {B ε L δ D W : ℝ} {T : State → State} {x x' y y' : State} {a : ℕ → ℝ}

lemma shift_size {p q V : State} {θ A : ℝ} (hd : 0 < D) (hw : 0 < W)
    (hv : 1 ≤ D * ‖V‖) (hA : ∀ s : ℝ, A ≤ ‖q-p+s • V‖)
    (hb : ‖q-p‖ ≤ W*A) :
    |θ| + ‖q-p‖ ≤ (D * (1+W) + W) * ‖q-p+θ • V‖ := by
  have he := norm_sub_norm_le (θ • V) (-(q-p))
  rw [norm_neg,sub_neg_eq_add,add_comm (θ • V),norm_smul,Real.norm_eq_abs] at he
  have hq := hb.trans (mul_le_mul_of_nonneg_left (hA θ) hw.le)
  have ht := mul_le_mul_of_nonneg_left hv (abs_nonneg θ)
  have e := mul_le_mul_of_nonneg_left he hd.le
  have e' := mul_le_mul_of_nonneg_left hq hd.le
  linarith

lemma shift_comparison {p q z z' b V : State} {θ A e : ℝ} (hd : 0 < D) (hw : 0 < W)
    (hv : 1 ≤ D * ‖V‖) (hA : ∀ s : ℝ, A ≤ ‖q-p+s • V‖)
    (hb : ‖q-p‖ ≤ W*A) (hs : D * |θ| * (D*(1+W)+W) ≤ 1/4)
    (he : ‖(b-q) - θ • V‖ ≤ D * |θ| * (|θ| + ‖q-p‖))
    (hz : ‖z-p‖ ≤ e) (hz' : ‖z'-b‖ ≤ e)
    (cross : 8*W*e ≤ ‖q-p‖ ∨ 8*W*e ≤ ‖z'-z‖) :
    A/2 ≤ ‖z'-z‖ := by
  by_cases hx : 8*W*e ≤ ‖q-p‖
  · have η : 8*e ≤ A := by
      apply (mul_le_mul_iff_right₀ hw).mp
      linarith
    have H := shift_size (θ := θ) hd hw hv hA hb
    have k := he.trans (mul_le_mul_of_nonneg_left H (mul_nonneg hd.le (abs_nonneg _)))
    rw [← mul_assoc] at k
    have h₁ := k.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    have h₂ := norm_sub_norm_le (q-p+θ • V) (b-p)
    rw [norm_sub_rev (q-p+θ • V),show (b-p) - (q-p+θ • V) = (b-q) - θ • V by abel] at h₂
    have h₃ := norm_sub_le_norm_sub_add_norm_sub b z' p
    have h₄ := norm_sub_le_norm_sub_add_norm_sub z' z p
    rw [norm_sub_rev b z'] at h₃
    linarith [hA θ]
  · have h := hA 0
    rw [zero_smul,add_zero] at h
    linarith [cross.resolve_left hx,norm_nonneg (z'-z)]

lemma iterate_commute (g : GeometricConclusions F Φ) (σ θ : ℝ) (x : State) (n : ℕ) :
    (Φ σ)^[n] (Φ θ x) = Φ θ ((Φ σ)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,g.flow.action,g.flow.action,add_comm]

lemma ShiftControl.ordinary (h : ShiftControl B ε F T x x' a)
    (hd : Differentiable ℝ T)
    (hl : ∀ p v w, ‖(T (p+v) - T p - fderiv ℝ T p v) -
      (T (p+w) - T p - fderiv ℝ T p w)‖ ≤ L * max ‖v‖ ‖w‖ * ‖v-w‖) :
    Control B ε L T x x' a := by
  refine ⟨hd,hl,h.pos,h.start,h.scale,h.step,h.growth,?_⟩
  intro n
  simpa only [zero_smul,add_zero] using! h.transverse n 0

lemma shift_transverse (h : ShiftControl B ε F T x x' a) {n : ℕ}
    (herr : ‖diffAt T x x' n - fderiv ℝ (T^[n]) x (x'-x)‖ ≤ a n * ‖x'-x‖ / (2*B)) (s : ℝ) :
    a n * ‖x'-x‖ / (2*B) ≤
      ‖T^[n] x'-T^[n] x + s • vector F unitRate (T^[n] x)‖ := by
  let d := fderiv ℝ (T^[n]) x (x'-x)
  let v := s • vector F unitRate (T^[n] x)
  have H := norm_sub_norm_le (d+v) (diffAt T x x' n + v)
  rw [add_sub_add_right_eq_sub,norm_sub_rev d] at H
  have K : 2 * (a n * ‖x'-x‖ / (2*B)) ≤ ‖d+v‖ := by
    rw [show 2 * (a n * ‖x'-x‖ / (2*B)) = a n * ‖x'-x‖ / B by ring]
    exact h.transverse n s
  change a n * ‖x'-x‖ / (2*B) ≤ ‖diffAt T x x' n + v‖
  change ‖diffAt T x x' n - d‖ ≤ _ at herr
  linarith

lemma first_pair (hb : 1 ≤ B) (he : 0 < ε) (hl : 0 < L) (hd : 0 < δ)
    (hs : budget B ε L δ ≤ 1/(2*B)) (h : Control B ε L T x x' a)
    (hne : x' ≠ x) (hy : Tracks T δ ε x y) (y' : State) :
    ∃ n : ℕ, Near T δ ε x x x' n ∧ Near T δ ε x y y' n ∧
      (8*δ*exp (-2*ε*n) ≤ ‖diffAt T x x' n‖ ∨
       8*δ*exp (-2*ε*n) ≤ ‖diffAt T y y' n‖) := by
  classical
  have hex : ∃ n : ℕ, 8*δ*exp (-2*ε*n) ≤ ‖diffAt T x x' n‖ ∨
      8*δ*exp (-2*ε*n) ≤ ‖diffAt T y y' n‖ := by
    obtain ⟨n,hn⟩ := h.crossing hb he hl hd hs hne
    exact ⟨n,Or.inl hn⟩
  let n := Nat.find hex
  have hn (j) (hj : j < n) := not_or.mp (Nat.find_min hex hj)
  refine ⟨n,source_near hd (fun j hj => lt_of_not_ge (hn j hj).1),?_,Nat.find_spec hex⟩
  intro j hj
  have H : ‖diffAt T x y' j‖ ≤ ‖diffAt T y y' j‖ + ‖diffAt T x y j‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have K := hy.weaken he hd j
  apply max_le
  · linarith [lt_of_not_ge (hn j hj).2]
  · linarith [mul_pos hd (exp_pos (-2*ε*j))]

lemma crossing_final (hb : 1 ≤ B) (he : 0 < ε) (hl : 0 < L) (hd : 0 < δ)
    (hs : budget B ε L δ ≤ 1/(2*B)) (h : Control B ε L T x x' a)
    (h' : ShiftControl B ε F T x x' a) {n : ℕ} (hx : Near T δ ε x x x' n)
    (hy : Near T δ ε x y y' n)
    (hn : 8*δ*exp (-2*ε*n) ≤ ‖diffAt T x x' n‖ ∨ 8*δ*exp (-2*ε*n) ≤ ‖diffAt T y y' n‖)
    {b : State} {θ e : ℝ} (hd' : 0 < D)
    (hv : 1 ≤ D * ‖vector F unitRate (T^[n] x)‖)
    (hθ : D * |θ| * (D*(1+4*B^2)+4*B^2) ≤ 1/4)
    (ht : ‖(b - T^[n] x') - θ • vector F unitRate (T^[n] x)‖ ≤
      D * |θ| * (|θ| + ‖T^[n] x' - T^[n] x‖))
    (hsmall : 4*B^2 * e ≤ δ*exp (-2*ε*n))
    (hz : ‖T^[n] y - T^[n] x‖ ≤ e) (hz' : ‖T^[n] y' - b‖ ≤ e) :
    ‖x-x'‖ ≤ 8*B^2 * ‖y-y'‖ := by
  have hp := one_pos.trans_le hb
  obtain ⟨H,H'⟩ := h.near_bound hb he hl hd hs hx
  have K := (h.near_bound hb he hl hd hs hy).2
  have ha : ‖T^[n] x'-T^[n] x‖ ≤ (4*B^2)*(a n * ‖x'-x‖ / (2*B)) := by
    refine H'.trans_eq ?_
    field_simp
    ring
  have hm : 8*(4*B^2)*e ≤ 8*δ*exp (-2*ε*n) := by linarith
  have ht' := shift_comparison hd' (by positivity : 0 < 4*B^2) hv (shift_transverse h' H)
    ha hθ ht hz hz' (hn.imp (hm.trans ·) (hm.trans ·))
  have g : a n * ‖x'-x‖ / (2*B) ≤ 2 * ‖diffAt T y y' n‖ := by
    unfold diffAt
    linarith
  rw [norm_sub_rev x x',norm_sub_rev y y']
  have k := (div_le_iff₀ (by positivity : 0 < 2*B)).mp
    (g.trans (mul_le_mul_of_nonneg_left K (by norm_num)))
  apply (mul_le_mul_iff_right₀ (h.pos n)).mp
  linarith

theorem shift_estimate (g : GeometricConclusions F Φ)
    (hb : 1 ≤ B) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ (σ : ℝ), σ^2 = 1 →
      ∀ (x x' y y' : State) (a : ℕ → ℝ) (θ : ℝ),
      ShiftControl B ε F (Φ σ) x x' a → |θ| ≤ δ →
      Tracks (Φ σ) δ ε x y → Tracks (Φ σ) δ ε (Φ θ x') y' →
      ‖x-x'‖ ≤ C * ‖y-y'‖ := by
  obtain ⟨L,hL,hall⟩ := geodesic_unit_bounds g
  obtain ⟨D,hD,hv,hfirst⟩ := uniform_shift g
  obtain ⟨δ,hd,hs⟩ := choose_delta hb he hL
  have hp := one_pos.trans_le hb
  let R := D*(D*(1+4*B^2)+4*B^2)
  have hr : 0 < R := by unfold R; positivity
  let d := min δ (min (δ/(4*B^2)) ((1/4)/R))
  have hd' : 0 < d := lt_min hd (lt_min (div_pos hd (by positivity)) (div_pos (by norm_num) hr))
  refine ⟨d,hd',8*B^2,by positivity,?_⟩
  intro σ hσ x x' y y' a θ H hθ hy hy'
  by_cases hx : x' = x
  · rw [hx,sub_self,norm_zero]
    positivity
  have hu : |σ| ≤ 1 := by rcases sq_eq_one_iff.mp hσ with rfl|rfl <;> simp
  have h := H.ordinary (g.flow.diff σ)
    (taylor_lip hL.le (g.flow.diff σ) (hall σ hu).2.2)
  have hxy : Tracks (Φ σ) δ ε x y := fun n =>
    (hy n).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (exp_pos _).le)
  obtain ⟨n,h₁,h₂,hn⟩ := first_pair hb he hL hd hs h hx hxy y'
  have hz' := hy'.weaken he hd' n
  unfold diffAt at hz'
  rw [iterate_commute g] at hz'
  refine crossing_final hb he hL hd hs h H h₁ h₂ hn hD (hv _) ?_
    (hfirst _ _ θ) ?_ (hy.weaken he hd' n) hz'
  · have Ht : |θ| ≤ (1/4)/R :=
      hθ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have K := (le_div_iff₀ hr).mp Ht
    unfold R at K
    linarith
  · have hsmall : d ≤ δ/(4*B^2) := (min_le_right _ _).trans (min_le_left _ _)
    have K := (le_div_iff₀ (by positivity : 0 < 4*B^2)).mp hsmall
    rw [← mul_assoc,mul_comm (4*B^2)]
    exact mul_le_mul_of_nonneg_right K (exp_pos _).le

end Gases.Surface
