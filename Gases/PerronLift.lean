module

public import Gases.PerronArcs
public import Gases.PerronFamily
public import Gases.FiberTaylor

@[expose] public section
/-! Stable curves for the actual lifted flow. First follow the translated
time-one maps. The uniform Lipschitz bound at times of absolute value
at most one fills the intervals between consecutive integers. -/
noncomputable section
namespace Gases.Surface
open ODE Real Set Metric Filter Topology

variable {P F : ℝ → ℝ → ℝ} {e t σ : ℝ} {Φ : ℝ → State → State}
    {p v : State} {r η C L : ℝ} {J : State →L[ℝ] State} {u : State → ℕ → State}

def unitDifference (Φ : ℝ → State → State) (p : State) (σ : ℝ) (n : ℕ) (w : State) :=
  Φ σ (Φ (σ*n) p + w) - Φ σ (Φ (σ*n) p)

def arcCandidate (p v : State) (u : State → ℕ → State) (s : ℝ) :=
  p + u (s • v) 0

lemma signed_unit_abs (dir : σ^2 = 1) : |σ| = 1 := by
  rcases sq_eq_one_iff.mp dir with rfl|rfl <;> simp

lemma signed_norm (hv : ‖v‖ = 1) (s : ℝ) : ‖s • v‖ = |s| := by
  rw [norm_smul,hv,mul_one,Real.norm_eq_abs]

lemma arc_tangent (hv : ‖v‖ = 1) (hj : J v = v)
    (h : Perron.Family η r C (unitDifference Φ p σ) J u)
    {s t : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ r) :
    ‖(arcCandidate p v u s - arcCandidate p v u t) - (s-t) • v‖ ≤
      C * max |s| |t| * |s-t| := by
  have H := h.tangent (s • v) (t • v) (by rwa [signed_norm hv]) (by rwa [signed_norm hv])
  rw [← sub_smul,map_smul,hj,signed_norm hv,signed_norm hv,signed_norm hv] at H
  rw [arcCandidate,arcCandidate,add_sub_add_left_eq_sub]
  exact H

lemma arc_lower (hv : ‖v‖ = 1) (hj : J v = v)
    (h : Perron.Family η r C (unitDifference Φ p σ) J u)
    {s t : ℝ} (hs : |s| ≤ min r ((1/2)/C)) (ht : |t| ≤ min r ((1/2)/C)) :
    |s-t|/2 ≤ ‖arcCandidate p v u s - arcCandidate p v u t‖ := by
  obtain ⟨hs,hs'⟩ := le_min_iff.mp hs
  obtain ⟨ht,ht'⟩ := le_min_iff.mp ht
  have H := arc_tangent hv hj h hs ht
  have b : C * max |s| |t| ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ h.constant).mp (max_le hs' ht')
  have E := norm_sub_norm_le ((s-t) • v) (arcCandidate p v u s - arcCandidate p v u t)
  rw [signed_norm hv] at E
  rw [norm_sub_rev] at H
  linarith [H.trans (mul_le_mul_of_nonneg_right b (abs_nonneg (s-t)))]

lemma discrete_motion (g : GeometricConclusions F Φ)
    (h : Perron.Family η r C (unitDifference Φ p σ) J u) {a : State} (ha : ‖a‖ ≤ r)
    (n : ℕ) : Φ (σ*n) (p + u a 0) = Φ (σ*n) p + u a n := by
  induction n with
  | zero => simp [g.flow.start]
  | succ n ih =>
    rw [Nat.cast_succ,show σ*((n:ℝ)+1) = σ + σ*n by ring,
      ← g.flow.action,← g.flow.action σ (σ*n) p,ih,h.motion a ha,unitDifference,add_sub_cancel]

lemma arc_estimate (g : GeometricConclusions F Φ) (hv : ‖v‖ = 1)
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

lemma continuous_estimate (g : GeometricConclusions F Φ) (dir : σ^2 = 1)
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

theorem stable_arc (d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (dir : σ^2 = 1) (hv : ‖v‖ = 1) (h : LinearInput Φ p v σ) :
    ∃ (r c C : ℝ) (γ : ℝ → State), StableArc Φ p v σ r c C γ := by
  obtain ⟨η,K,B,D,H⟩ := h
  obtain ⟨L,hL,hb⟩ := geodesic_taylor d g
  have htay := (hb σ (signed_unit_abs dir).le).2.2
  have hp : Perron.Bounds η K L (unitDifference Φ p σ) (unitDerivative Φ p σ) B D :=
    ⟨H.eta,H.k,hL,by simp [unitDifference],fun n =>
      htay (Φ (σ*n) p),H.split,H.forward,H.backward,H.stable,H.other⟩
  obtain ⟨r,C,u,hu⟩ := hp.exists_family
  let R := min r ((1/2)/C)
  let M := max C (L*C*exp (2*η))
  have hr : 0 < R := lt_min hu.radius (div_pos (by norm_num) hu.constant)
  have hc : 0 < 2*η := mul_pos two_pos H.eta
  have hC : C ≤ M := le_max_left _ _
  have hM : 0 < M := hu.constant.trans_le hC
  refine ⟨R,2*η,M,arcCandidate p v u,hr,hc,hM,?_,
    fun _ _ hs ht => arc_lower hv H.fixed hu hs ht,?_,?_⟩
  · simp [arcCandidate,hu.origin]
  · intro s t hs ht
    have Hs := hs.trans (min_le_left _ _)
    have Ht := ht.trans (min_le_left _ _)
    exact (arc_tangent hv H.fixed hu Hs Ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (abs_nonneg _))
  · intro s t hs ht z hz
    have Hs := hs.trans (min_le_left _ _)
    have Ht := ht.trans (min_le_left _ _)
    refine (continuous_estimate g dir hL (fun s hs => (hb s hs).1) hu.constant H.eta
      (abs_nonneg (s-t)) (arc_estimate g hv hu Hs Ht) z hz).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (exp_pos _).le) (abs_nonneg _)

end Gases.Surface
