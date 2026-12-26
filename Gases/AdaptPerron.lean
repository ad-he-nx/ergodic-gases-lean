module

public import Gases.AdaptTaylor
public import Gases.PerronSmooth

@[expose] public section
/-! Stable curves for a flow with a marked negative-curvature region.
The local fixed point uses only differentiability and the uniform
unit-time estimates. -/
noncomputable section
namespace Gases.Adaptive
open ODE Real Set Metric Filter Topology Perron Surface
open scoped NNReal ContDiff BoundedContinuousFunction

variable [Mask] {F : ℝ → ℝ → ℝ} {σ : ℝ} {Φ : ℝ → State → State}
    {p v : State} {r η C L : ℝ} {J : State →L[ℝ] State} {u : State → ℕ → State}

lemma discrete_motion (g : Geo F Φ)
    (h : Perron.Family η r C (unitDifference Φ p σ) J u) {a : State} (ha : ‖a‖ ≤ r)
    (n : ℕ) : Φ (σ*n) (p + u a 0) = Φ (σ*n) p + u a n := by
  induction n with
  | zero => simp [g.flow.start]
  | succ n ih =>
    rw [Nat.cast_succ,show σ*((n:ℝ)+1) = σ + σ*n by ring,
      ← g.flow.action,← g.flow.action σ (σ*n) p,ih,h.motion a ha,unitDifference,add_sub_cancel]

lemma arc_estimate (g : Geo F Φ) (hv : ‖v‖ = 1)
    (h : Perron.Family η r C (unitDifference Φ p σ) J u)
    {s t : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ r) (n : ℕ) :
    ‖Φ (σ*n) (arcCandidate p v u s) - Φ (σ*n) (arcCandidate p v u t)‖ ≤
      C * exp (-2*η*n) * |s-t| := by
  have hs' : ‖s • v‖ ≤ r := by rwa [signed_norm hv]
  have ht' : ‖t • v‖ ≤ r := by rwa [signed_norm hv]
  have he := h.estimate _ _ hs' ht' n
  rw [← sub_smul,signed_norm hv] at he
  rw [arcCandidate,arcCandidate,discrete_motion g h hs',discrete_motion g h ht',
    add_sub_add_left_eq_sub]
  exact he

lemma continuous_estimate (g : Geo F Φ) (dir : σ^2 = 1)
    (hL : 0 < L) (hl : ∀ s : ℝ, |s| ≤ 1 → ∀ p q, ‖Φ s p - Φ s q‖ ≤ L * ‖p-q‖)
    {x y : State} (hc : 0 < C) (hη : 0 < η) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ n : ℕ, ‖Φ (σ*n) x - Φ (σ*n) y‖ ≤ C * exp (-2*η*n) * a)
    (z : ℝ) (hz : 0 ≤ z) :
    ‖Φ (σ*z) x - Φ (σ*z) y‖ ≤ (L*C*exp (2*η)) * exp (-(2*η*z)) * a := by
  let n := ⌊z⌋₊
  let b := σ * (z-n)
  have hn : (n : ℝ) ≤ z := Nat.floor_le hz
  have hn' : z < n + (1:ℝ) := Nat.lt_floor_add_one _
  have hb : |b| ≤ 1 := by
    rw [show b = σ*(z-n) from rfl,abs_mul,signed_unit_abs dir,one_mul,
      abs_of_nonneg (sub_nonneg.mpr hn)]
    linarith
  rw [show σ*z = b+σ*n by unfold b; ring,← g.flow.action,← g.flow.action b (σ*n) y]
  refine (hl _ hb _ _).trans ((mul_le_mul_of_nonneg_left (he n) hL.le).trans ?_)
  have H : exp (-2*η*n) ≤ exp (2*η) * exp (-(2*η*z)) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by nlinarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left H hc.le) ha) hL.le).trans_eq ?_
  ring

lemma unit_linearizes (g : Geo F Φ) (hL : 0 < L)
    (hjac : ∀ p q, ‖fderiv ℝ (Φ σ) p - fderiv ℝ (Φ σ) q‖ ≤ L * ‖p-q‖)
    (p : State) (η : ℝ) (w : ℕ →ᵇ State) :
    ∃ D, Linearizes η L (unitDifference Φ p σ) (unitDerivative Φ p σ) w D := by
  let f := Φ σ
  let q (j : ℕ) := Φ (σ*j) p
  let G (j : ℕ) := fderiv ℝ f (q j + orbit η w j)
  let A (j : ℕ) := fderiv ℝ f (q j)
  refine ⟨fun j => G j - A j,?_,?_⟩
  · intro j a
    have H : ‖G j - A j‖ ≤ L * ‖orbit η w j‖ := by
      simpa only [add_sub_cancel_left] using! hjac (q j + orbit η w j) (q j)
    exact ((G j - A j).le_opNorm a).trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))
  · intro z j
    have H := taylor_lip hL.le (g.flow.diff σ) hjac (q j + orbit η w j) (orbit η (z-w) j) 0
    simp only [add_zero,sub_self,map_zero,sub_zero,norm_zero,max_eq_left (norm_nonneg _)] at H
    rw [sq,← mul_assoc]
    refine le_trans (le_of_eq ?_) H
    change ‖(f (q j + orbit η z j) - f (q j) - A j (orbit η z j)) -
      (f (q j + orbit η w j) - f (q j) - A j (orbit η w j)) -
      (G j - A j) (orbit η (z-w) j)‖ =
      ‖f (q j + orbit η w j + orbit η (z-w) j) - f (q j + orbit η w j) -
        G j (orbit η (z-w) j)‖
    rw [← orbit_sub,add_assoc (q j),add_sub_cancel,ContinuousLinearMap.sub_apply,
      map_sub (A j)]
    congr 1
    abel

theorem stable_arc_C1 (_d : General.Symmetric F) (g : Geo F Φ)
    (dir : σ^2 = 1) (hv : ‖v‖ = 1) (h : LinearInput Φ p v σ) :
    ∃ (r c C : ℝ) (γ γ' : ℝ → State), StableArc Φ p v σ r c C γ ∧
      ArcRegular r C γ γ' ∧ ContDiffOn ℝ 1 γ (Ioo (-r) r) := by
  obtain ⟨η,K,B,D,H⟩ := h
  obtain ⟨L,hL,hb⟩ := geodesic_unit_bounds g
  have hjac := (hb σ (signed_unit_abs dir).le).2.2
  have hp : Perron.Bounds η K L (unitDifference Φ p σ) (unitDerivative Φ p σ) B D :=
    ⟨H.eta,H.k,hL,by simp [unitDifference],fun n =>
      taylor_lip hL.le (g.flow.diff σ) hjac (Φ (σ*n) p),
      H.split,H.forward,H.backward,H.stable,H.other⟩
  obtain ⟨r,C,A,u,z,hu,hA,ht⟩ := hp.regular_family (unit_linearizes g hL hjac p η) hv
  let R := min (r/2) ((1/2)/C)
  let M := max C (max (L*C*exp (2*η)) (2*A))
  have hr : 0 < R := lt_min (half_pos hu.radius) (div_pos (by norm_num) hu.constant)
  have hr' : R < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hu.radius)
  have hr'' : R ≤ min r ((1/2)/C) := le_min hr'.le (min_le_right _ _)
  have hc : 0 < 2*η := mul_pos two_pos H.eta
  have hC : C ≤ M := le_max_left _ _
  have hM : 0 < M := hu.constant.trans_le hC
  have hL' : L*C*exp (2*η) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hA' : 2*A ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have reg : ArcRegular R M (arcCandidate p v u) z := by
    refine regular_of_remainder hA ?_ hr' hA'
    intro s t hs ht'
    rw [arcCandidate,arcCandidate,add_sub_add_left_eq_sub]
    exact ht s t hs ht'
  refine ⟨R,2*η,M,arcCandidate p v u,z,?_,reg,reg.smooth hM⟩
  refine ⟨hr,hc,hM,?_,
    fun _ _ hs ht => arc_lower hv H.fixed hu (hs.trans hr'') (ht.trans hr''),?_,?_⟩
  · simp [arcCandidate,hu.origin]
  · intro s t hs ht
    exact (arc_tangent hv H.fixed hu (hs.trans hr'.le) (ht.trans hr'.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (abs_nonneg _))
  · intro s t hs ht z hz
    refine (continuous_estimate g dir hL (fun s hs => (hb s hs).1) hu.constant H.eta
      (abs_nonneg (s-t)) (arc_estimate g hv hu (hs.trans hr'.le) (ht.trans hr'.le)) z hz).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL'
      (exp_pos _).le) (abs_nonneg _)

theorem stable_arc (d : General.Symmetric F) (g : Geo F Φ)
    (dir : σ^2 = 1) (hv : ‖v‖ = 1) (h : LinearInput Φ p v σ) :
    ∃ (r c C : ℝ) (γ : ℝ → State), StableArc Φ p v σ r c C γ := by
  obtain ⟨r,c,C,γ,_,ha,_⟩ := stable_arc_C1 d g dir hv h
  exact ⟨r,c,C,γ,ha⟩

end Gases.Adaptive
