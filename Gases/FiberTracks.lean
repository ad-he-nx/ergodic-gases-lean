module

public import Gases.FiberStart
public import Gases.FiberSide

@[expose] public section
/-! Estimates along all points of a pulled-back side. A finite pullback
only changes the prefactor and the starting time in the tracking bound.
The local stable tangent has zero contact because its forward translates
tend to zero and the contact functional is both bounded and invariant. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter MeasureTheory

def Tracks (Φ : ℝ → State → State) (d b : ℝ) (γ : ℝ → State) : Prop :=
  ∃ c C T : ℝ, 0 < c ∧ 0 < C ∧ ∀ u ∈ Icc (0:ℝ) b, ∀ v ∈ Icc (0:ℝ) b,
    ∀ s : ℝ, T ≤ s → ‖Φ (d*s) (γ u) - Φ (d*s) (γ v)‖ ≤ C * exp (-(c*s)) * |u-v|

def PushedPair (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p : State)
    (d h r L : ℝ) (x : State) : Prop :=
  ∃ (b c : ℝ) (γ V δ W : ℝ → State),
    LongSide F Φ p d h r b L γ V ∧ LongSide F Φ p d h r c L δ W ∧
    γ 0 = x ∧ δ 0 = x ∧ V 0 = -W 0 ∧ Tracks Φ d b γ ∧ Tracks Φ d c δ

variable {F P : ℝ → ℝ → ℝ} {e t : ℝ} {Φ : ℝ → State → State}
  {p x y v w : State} {d h ε α r T b b' L C c : ℝ} {N : ℕ} {γ V : ℝ → State}

lemma Tracks.pull (g : GeometricConclusions F Φ) (a : Tracks Φ d b γ)
    (h : b' ≤ b) (T : ℝ) (hw : proj N w = 0) :
    Tracks Φ d b' (pullArc Φ d T w γ) := by
  obtain ⟨c,C,t,hc,hC,H⟩ := a
  refine ⟨c,C*exp (c*T),t+T,hc,by positivity,fun u hu v hv s hs => ?_⟩
  have E (u) : Φ (d*s) (pullArc Φ d T w γ u) = Φ (d*(s-T)) (γ u) + w := by
    have H := (deck_transport g hw (d*T) (γ u) 0).1
    rw [show d*s = d*(s-T)+d*T by ring,←g.flow.action]
    change Φ _ (Φ (d*T) (Φ (-(d*T)) (γ u) + w)) = _
    rw [H]
    exact g.flow.period (v:=w) (fun y => g.periods.compatible (by rw [proj_add N,hw,add_zero])) _ _
  rw [E,E,add_sub_add_right_eq_sub]
  refine (H u (Icc_subset_Icc_right h hu) v (Icc_subset_Icc_right h hv) (s-T)
    (by linarith)).trans_eq ?_
  rw [mul_assoc C (exp (c*T)),← exp_add,show c*T + -(c*s) = -(c*(s-T)) by ring]

lemma StableArc.tangent_tracking (g : GeometricConclusions F Φ)
    (a : StableArc Φ x v d r c C γ) {u : ℝ} (hu : |u| < r)
    (hd : HasDerivAt γ w u) (s : ℝ) (hs : 0 ≤ s) :
    ‖liftT Φ (γ u) w (d*s)‖ ≤ C * exp (-(c*s)) := by
  have H := (g.flow.diff (d*s) (γ u)).hasFDerivAt.comp_hasDerivAt _ hd
  unfold liftT
  rw [←H.deriv]
  apply norm_deriv_le_of_lip' (mul_pos a.constant (exp_pos _)).le
  filter_upwards [Ioo_mem_nhds (abs_lt.mp hu).1 (abs_lt.mp hu).2] with z hz
  rw [Real.norm_eq_abs]
  exact a.tracking z u (abs_lt.mpr hz).le hu.le s hs

lemma StableArc.tangent_contact (g : GeometricConclusions F Φ)
    (a : StableArc Φ x v d r c C γ) {u : ℝ} (hu : |u| < r)
    (hd : HasDerivAt γ w u) : contact F (γ u) w = 0 := by
  obtain ⟨K,hK,b,_⟩ := frame_functional_bound g
  by_contra hn
  let A := |contact F (γ u) w|
  have hA : 0 < A := abs_pos.mpr hn
  have hc := a.rate
  have hC := a.constant
  have hk : 0 < K := zero_lt_one.trans_le hK
  let s := K*C/A/c
  have hs : 0 ≤ s := by unfold s; positivity
  have H : A ≤ K * (C * exp (-(c*s))) := by
    unfold A
    rw [←g.invariant (γ u) w (d*s)]
    exact (b _ _).trans (mul_le_mul_of_nonneg_left (a.tangent_tracking g hu hd s hs) hk.le)
  rw [exp_neg,←mul_assoc,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at H
  have eq : c*s = K*C/A := mul_div_cancel₀ _ hc.ne'
  have e := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*s)) hA.le).trans H
  rw [eq,mul_add,mul_div_cancel₀ _ hA.ne',mul_one] at e
  linarith

end Gases.Surface
