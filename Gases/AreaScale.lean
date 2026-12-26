module

public import Gases.Dichotomy
public import Gases.PerronLift

@[expose] public section
/-! Distortion of the transverse derivative. The area invariant
allows stable estimates to control expansion in the other direction. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
variable {N : ℕ} {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ η k : ℝ}
  {p v w : State}
local instance areaCirc : Fact (0 < 2*π) := ⟨by positivity⟩

theorem typical_arcs [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : GeometricConclusions (metricLog P t e) Φ) (dir : σ^2 = 1) :
    ∀ᵐ x ∂geoVolume (metricLog P t e) k N, x ∈ exterior (metricLog P t e) N →
      ∀ p : State, proj N p = x →
        ∃ (v w : State) (r c C : ℝ) (γ : ℝ → State),
          Opposite (metricLog P t e) Φ p v w σ ∧ ‖v‖ = 1 ∧ StableArc Φ p v σ r c C γ := by
  filter_upwards [ae_dichotomy d hk g dir] with x hx ho p hp
  obtain ⟨v,w,hv,pair,inp⟩ := hx ho p hp
  obtain ⟨r,c,C,γ,a⟩ := stable_arc d g dir hv inp
  exact ⟨v,w,r,c,C,γ,pair,hv,a⟩

lemma shrink_rate {h c c' : ℝ} {S : ℕ → Prop} {k : ℝ → ℝ}
    (r : BG.Regular k h c S) (hc' : 0 < c') (le : c' ≤ c) :
    BG.Regular k h c' S := by
  refine ⟨r.pos,r.small,hc',r.start,r.dense,r.good,?_⟩
  intro j hj J D eq b hb hi
  have H := r.gains j hj J D eq b hb hi
  have u := mul_le_mul_of_nonneg_right le (show 0 ≤ b-j by linarith)
  have v := mul_nonneg hc'.le (show 0 ≤ b-j by linarith)
  rcases le_total 0 (J j * D j) with pos|neg
  · exact ⟨(mul_le_mul_of_nonneg_right (exp_le_exp.mpr u) pos).trans H.1,
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith : -(c'*(b-j)) ≤ c*(b-j))) pos).trans H.1⟩
  · exact ⟨(mul_le_mul_of_nonpos_right (exp_le_exp.mpr
      (by linarith : -(c*(b-j)) ≤ c'*(b-j))) neg).trans H.2,
      (mul_le_mul_of_nonpos_right (exp_le_exp.mpr (neg_le_neg u)) neg).trans H.2⟩

lemma minimise_plane (a b c d : ℝ) :
    ∃ t : ℝ, ((a+t*c)^2+(b+t*d)^2) * (c^2+d^2) = (a*d-c*b)^2 := by
  by_cases H : c^2+d^2 = 0
  · have hc : c = 0 := by nlinarith [sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg c]
    exact ⟨0,by simp [hc,hd]⟩
  refine ⟨-(a*c+b*d)/(c^2+d^2),?_⟩
  field_simp
  ring

lemma minimise_state {A : ℝ} (ha : 0 < A) (cmp : Comparison F A)
    (hv : contact F p v = 0) (hw : contact F p w = 0) :
    ∃ t : ℝ, ‖v + t • w‖ * ‖w‖ ≤ A * |area F p v w| := by
  obtain ⟨t,h⟩ := minimise_plane (J F p v) (R F p v) (J F p w) (R F p w)
  have u := (cmp _ _ (contact_add_zero hv (contact_scale_zero t hw))).1
  have y := (cmp _ _ hw).1
  refine ⟨t,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,mul_pow,sq_abs,area,← h]
  have hj : J F p (v + t • w) = J F p v + t * J F p w :=
    (map_add (jLin F p) v (t • w)).trans
      (congrArg ((jLin F p) v + ·) (map_smul (jLin F p) t w))
  have hr : R F p (v + t • w) = R F p v + t * R F p w :=
    (map_add (rLin F p) v (t • w)).trans
      (congrArg ((rLin F p) v + ·) (map_smul (rLin F p) t w))
  rw [hj,hr] at u
  exact (mul_le_mul u y (sq_nonneg _) (by positivity)).trans_eq (by ring)

def sizeAt (Φ : ℝ → State → State) (p v : State) (σ : ℝ) (n : ℕ) :=
  ‖liftT Φ p v (σ*n)‖

lemma size_zero (g : GeometricConclusions F Φ) (p v : State) (σ : ℝ) :
    sizeAt Φ p v σ 0 = ‖v‖ := by
  have e : Φ 0 = id := funext g.flow.start
  simp only [sizeAt,Nat.cast_zero,mul_zero,liftT,e,fderiv_id,ContinuousLinearMap.id_apply]

lemma sizeAt_pos (g : GeometricConclusions F Φ) (p : State) (hv : v ≠ 0) (σ : ℝ) (n : ℕ) :
    0 < sizeAt Φ p v σ n := by
  apply norm_pos_iff.mpr
  intro h
  have e := g.flow.undo p v (σ*n)
  rw [show fderiv ℝ (Φ (σ*n)) p v = 0 from h,map_zero] at e
  exact hv e.symm

lemma size_product (g : GeometricConclusions F Φ) (pair : Opposite F Φ p v w σ)
    {A B : ℝ} (ha : 0 < A) (cmp : Comparison F A)
    (hb : 0 < B) (est : VEstimates Φ p v w σ η B) (n j : ℕ) (hjn : j ≤ n) :
    sizeAt Φ p v σ n * sizeAt Φ p w σ j ≤
      B * A * |area F p v w| * exp (η*j - 3*η*((n:ℝ)-j)) := by
  obtain ⟨b,hb'⟩ := minimise_state ha cmp
    ((g.invariant p v (σ*j)).trans pair.cv) ((g.invariant p w (σ*j)).trans pair.cw)
  rw [area_preserved g.smooth g.flow] at hb'
  have H := (est 1 b).1 n j hjn
  rw [one_smul,liftT,liftT,map_add,map_smul] at H
  refine (mul_le_mul_of_nonneg_right H (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq (by ring)

end Gases.Surface
