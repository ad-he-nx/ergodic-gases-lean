module

public import Gases.AdaptTaylor
public import Gases.FiberCrossing

@[expose] public section
/-! Short time estimates and intersections at a point of the chosen section. -/
noncomputable section
namespace Gases.Adaptive
open Surface Set Real Pole ODE Topology Metric Filter MeasureTheory
variable [Mask]
set_option linter.unusedSectionVars false

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}

lemma local_jacobian (g : Geo F Φ) (p : State) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → ∀ x ∈ closedBall p r,
      ‖fderiv ℝ (Φ t) x - ContinuousLinearMap.id ℝ State‖ ≤ ε := by
  obtain ⟨K,hK,hl⟩ := geodesic_unit_bounds g
  have H := (g.flow.tangent p 0).continuousAt
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp H (ε/2) (half_pos he)
  let r := min 1 (min (δ/2) (ε/2/K))
  refine ⟨r,by unfold r; positivity,fun t ht x hx => ?_⟩
  have ht' : |t| < δ := lt_of_le_of_lt (ht.trans
    ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hδ)
  have hc := hd (x := t) (by rwa [dist_zero_right,Real.norm_eq_abs])
  rw [dist_eq_norm,show Φ 0 = id from funext g.flow.start,fderiv_id] at hc
  have a : ‖x-p‖ ≤ ε/2/K := by
    rw [← dist_eq_norm]
    exact (mem_closedBall.mp hx).trans ((min_le_right _ _).trans (min_le_right _ _))
  have b := (hl t (ht.trans (min_le_left _ _))).2.2 x p
  have c := b.trans (show K * ‖x-p‖ ≤ ε/2 from by
    rw [mul_comm]; exact (le_div_iff₀ hK).mp a)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (Φ t) p) _).trans (by linarith)

lemma local_flow_slope (g : Geo F Φ) (p : State) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ s t : ℝ, |s| ≤ r → |t| ≤ r → ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r,
      ‖Φ s x - Φ t y - (x-y) - (s-t) • vector F unitRate p‖ ≤ ε * (‖x-y‖ + |s-t|) := by
  obtain ⟨a,ha,hjac⟩ := local_jacobian g p he
  let f := vector F unitRate
  have H : ContinuousAt (fun z : ℝ × State => f (Φ z.1 z.2)) (0,p) :=
    (g.field_smooth.continuous.comp g.flow.joint).continuousAt
  obtain ⟨b,hb,hf⟩ := Metric.continuousAt_iff.mp H ε he
  let r := min a (b/2)
  have hr : r < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  refine ⟨r,by unfold r; positivity,fun s t hs ht x hx y hy => ?_⟩
  have h₁ : ‖Φ s x - Φ s y - (x-y)‖ ≤ ε * ‖x-y‖ := by
    have H := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => g.flow.diff s z)
      (fun z hz => hjac s (hs.trans (min_le_left _ _)) z
        (closedBall_subset_closedBall (min_le_left _ _) hz)) hy hx
    exact H
  let γ (u : ℝ) := Φ u y - u • f p
  let D (u : ℝ) := f (Φ u y) - f p
  have d (u) : HasDerivAt γ (D u) u := by
    simpa only [γ,D,f,one_smul] using! (g.flow.motion y u).sub
      ((hasDerivAt_id' u).smul_const (f p))
  have c (u) (hu : u ∈ Icc (-r) r) : ‖D u‖ ≤ ε := by
    have h : dist (u,y) (0,p) < b := by
      rw [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs]
      exact (max_le (abs_le.mpr hu) (mem_closedBall.mp hy)).trans_lt hr
    simpa only [D,g.flow.start,dist_eq_norm] using! (hf h).le
  have h₂ := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (d z).hasDerivWithinAt) c (abs_le.mp ht) (abs_le.mp hs)
  rw [Real.norm_eq_abs] at h₂
  rw [show Φ s x - Φ t y - (x-y) - (s-t) • vector F unitRate p =
      (Φ s x - Φ s y - (x-y)) + (γ s - γ t) from by
    unfold γ f
    rw [sub_smul]
    abel,mul_add]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)


variable {κ M : ℝ}

theorem cone_crossing (g : Geo F Φ) (p : State)
    (hk : κ ∈ Ico 0 1) (hm : 0 < M) :
    ∃ ε R ρ K : ℝ, 0 < ε ∧ 0 < R ∧ 0 < ρ ∧ 0 < K ∧
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ γ δ : ℝ → State,
        ConeArc F p 1 κ ε M r γ → ConeArc F p (-1) κ ε M r δ →
        ‖γ 0 - p‖ ≤ ρ*r → ‖δ 0 - p‖ ≤ ρ*r → Crosses Φ r K γ δ := by
  let T := crossChart F p
  let L := ‖T‖ + 1
  let ε := (1-κ)/4
  let k := κ + 3*ε
  have he : 0 < ε := div_pos (sub_pos.mpr hk.2) (by norm_num)
  have hc : k ∈ Ico 0 1 := by unfold k ε; constructor <;> linarith [hk.1,hk.2]
  have hL : 0 < L := by unfold L; positivity
  have hT : ‖T‖ ≤ L := (lt_add_one _).le
  have bound (x) : ‖T x‖ ≤ L * ‖x‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  let ρ := (1-k) / (2*L)
  have hρ : 0 < ρ := div_pos (sub_pos.mpr hc.2) (by positivity)
  let η := ε/(L*(M+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨a,ha,hs⟩ := local_flow_slope g p hη
  let R := min 1 (a/(M+ρ+1))
  refine ⟨ε,R,ρ,L/(1-k),he,by unfold R; positivity,hρ,div_pos hL (sub_pos.mpr hc.2),?_⟩
  intro r hr hr' γ δ st un hγ hδ
  have har := (le_div_iff₀ (by positivity : 0 < M+ρ+1)).mp (hr'.trans (min_le_right _ _))
  have ha' : r ≤ a := by linarith [mul_pos hr hm,mul_pos hr hρ]
  have near (u : ℝ) (hu : |u| ≤ r) : δ u ∈ closedBall p a := by
    have H := un.lip u 0 hu (by simpa using! hr.le)
    rw [sub_zero] at H
    rw [mem_closedBall,dist_eq_norm]
    have b := norm_sub_le_norm_sub_add_norm_sub (δ u) (δ 0) p
    linarith [mul_le_mul_of_nonneg_left hu hm.le]
  have shift (s t u v : ℝ) (h₁ : |s| ≤ r) (h₂ : |t| ≤ r) (h₃ : |u| ≤ r) (h₄ : |v| ≤ r) :
      ‖T (Φ s (δ u) - Φ t (δ v) - (δ u - δ v) - (s-t) • vector F unitRate p)‖ ≤
        ε * max |u-v| |s-t| := by
    let B := max |u-v| |s-t|
    have a₁ : ‖δ u - δ v‖ ≤ M*B := (un.lip u v h₃ h₄).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le)
    have a₂ : |s-t| ≤ B := le_max_right _ _
    have a₃ : ‖δ u - δ v‖ + |s-t| ≤ (M+1)*B := by linarith
    have H := hs s t (h₁.trans ha') (h₂.trans ha') _ (near u h₃) _ (near v h₄)
    refine ((bound _).trans (mul_le_mul_of_nonneg_left
      (H.trans (mul_le_mul_of_nonneg_left a₃ hη.le)) hL.le)).trans_eq ?_
    have hM : 0 < M+1 := by positivity
    change L * (ε/(L*(M+1)) * ((M+1)*B)) = ε * B
    field_simp
  have ini : ‖T (crossingGap Φ γ δ 0)‖ ≤ (1-k)*r := by
    have eq : crossingGap Φ γ δ 0 = γ 0 - δ 0 := by simp [crossingGap,g.flow.start]
    rw [eq]
    have h : ‖γ 0 - δ 0‖ ≤ 2*ρ*r := by
      have H := norm_sub_le_norm_sub_add_norm_sub (γ 0) p (δ 0)
      rw [norm_sub_rev p] at H
      linarith
    refine ((bound _).trans (mul_le_mul_of_nonneg_left h hL.le)).trans_eq ?_
    unfold ρ
    field_simp
  obtain ⟨⟨z,hz,hz'⟩,b⟩ := crossing_criterion T (crossingGap Φ γ δ)
    (crossChart_zero F p) hr hc hT ini (cone_contraction st un hk.1 he.le shift)
  exact ⟨⟨z,hz,sub_eq_zero.mp hz'⟩,b⟩

end Gases.Adaptive
