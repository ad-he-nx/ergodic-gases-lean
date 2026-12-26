module

public import Gases.AdaptTaylor
public import Gases.HolonomyShift

@[expose] public section
/-! Shifted holonomy comparison on a marked negative-curvature section. -/
noncomputable section
namespace Gases.Adaptive
open Surface ODE Real Set Metric Filter Topology Function Holonomy
open scoped NNReal ContDiff

variable [Mask] {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State} {B ε : ℝ}

lemma unit_speed_inverse (g : Geo F Φ) :
    ∃ K : ℝ≥0, ∀ p : State, 1 ≤ (K : ℝ) * ‖vector F unitRate p‖ := by
  let f := vector F unitRate
  have hn (p : State) : ‖f p‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    have H := g.normal p
    rw [show vector F unitRate p = 0 from he] at H
    simp [contact] at H
  have D : Deck (fun p => ‖f p‖⁻¹) :=
    ⟨fun p => by simp only [f,g.periods.x p],fun p => by simp only [f,g.periods.y p],
      fun p => by simp only [f,g.periods.dir p]⟩
  have hc : Continuous (fun p => ‖f p‖⁻¹) :=
    g.field_smooth.continuous.norm.inv₀ hn
  obtain ⟨K,hK⟩ := D.bounded hc
  refine ⟨K,fun p => ?_⟩
  have h := hK p
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),← one_div] at h
  exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (hn p).symm)).mp h

lemma bounded_displacement (g : Geo F Φ) {R : ℝ}
    (hr : ∀ p : State, ‖vector F unitRate p‖ ≤ R) (p : State) (t : ℝ) :
    ‖Φ t p - p‖ ≤ R * |t| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => Φ s p) (f' := fun s => vector F unitRate (Φ s p))
    (fun s _ => (g.flow.motion p s).hasDerivWithinAt)
    (fun _ _ => hr _) (mem_univ 0) (mem_univ t)
  simpa only [g.flow.start,sub_zero,Real.norm_eq_abs] using! h

lemma flow_shift_bound (g : Geo F Φ) {R : ℝ≥0} {K : ℝ≥0}
    (hr : ∀ p : State, ‖vector F unitRate p‖ ≤ R)
    (hk : LipschitzWith K (vector F unitRate)) (p q : State) (t : ℝ) :
    ‖(Φ t q - q) - t • vector F unitRate p‖ ≤
      (K : ℝ) * (R * |t| + ‖q-p‖) * |t| := by
  let f (s : ℝ) := Φ s q - s • vector F unitRate p
  let f' (s : ℝ) := vector F unitRate (Φ s q) - vector F unitRate p
  have der (s : ℝ) : HasDerivAt f (f' s) s := by
    simpa only [one_smul] using! (g.flow.motion q s).sub
      ((hasDerivAt_id' s).smul_const (vector F unitRate p))
  have hb (s : ℝ) (hs : s ∈ closedBall (0:ℝ) |t|) :
      ‖f' s‖ ≤ (K : ℝ) * (R * |t| + ‖q-p‖) := by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs] at hs
    have H := hk.dist_le_mul (Φ s q) p
    rw [dist_eq_norm,dist_eq_norm] at H
    refine H.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    refine (norm_sub_le_norm_sub_add_norm_sub _ q _).trans (add_le_add_left ?_ _)
    exact (bounded_displacement g hr q s).trans (mul_le_mul_of_nonneg_left hs R.coe_nonneg)
  have he := (convex_closedBall (0 : ℝ) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (der s).hasDerivWithinAt) hb (mem_closedBall_self (abs_nonneg _))
    (show t ∈ closedBall (0:ℝ) |t| by rw [mem_closedBall_zero_iff,Real.norm_eq_abs])
  simp only [f,g.flow.start,zero_smul,sub_zero,Real.norm_eq_abs] at he
  rw [sub_right_comm]
  exact he

theorem uniform_shift (g : Geo F Φ) :
    ∃ D > (0:ℝ), (∀ p, 1 ≤ D * ‖vector F unitRate p‖) ∧
      ∀ p q θ, ‖(Φ θ q - q) - θ • vector F unitRate p‖ ≤ D * |θ| * (|θ| + ‖q-p‖) := by
  obtain ⟨A,hA⟩ := unit_speed_inverse g
  obtain ⟨⟨R,hR⟩,⟨K,hK⟩⟩ := g.periods.controlled g.field_smooth
  let D := 1 + (A:ℝ) + K * (R:ℝ) + K
  refine ⟨D,by unfold D; positivity,fun p => (hA p).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)),?_⟩
  · unfold D
    linarith [K.coe_nonneg,mul_nonneg K.coe_nonneg R.coe_nonneg]
  · intro p q θ
    refine (flow_shift_bound g hR hK p q θ).trans ?_
    have h₁ : (K:ℝ) * R ≤ D := by unfold D; linarith [A.coe_nonneg,K.coe_nonneg]
    have h₂ : (K:ℝ) ≤ D := by unfold D; linarith [A.coe_nonneg,mul_nonneg K.coe_nonneg R.coe_nonneg]
    rw [mul_right_comm D,mul_add,mul_add D,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) (abs_nonneg _)

lemma iterate_commute (g : Geo F Φ) (σ θ : ℝ) (x : State) (n : ℕ) :
    (Φ σ)^[n] (Φ θ x) = Φ θ ((Φ σ)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,g.flow.action,g.flow.action,add_comm]

theorem shift_estimate (g : Geo F Φ)
    (hb : 1 ≤ B) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ (σ : ℝ), σ^2 = 1 →
      ∀ (x x' y y' : State) (a : ℕ → ℝ) (θ : ℝ),
      ShiftControl B ε F (Φ σ) x x' a → |θ| ≤ δ →
      Holonomy.Tracks (Φ σ) δ ε x y → Holonomy.Tracks (Φ σ) δ ε (Φ θ x') y' →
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
  have hxy : Holonomy.Tracks (Φ σ) δ ε x y := fun n =>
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

end Gases.Adaptive
