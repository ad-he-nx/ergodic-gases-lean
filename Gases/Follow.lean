module

public import Gases.ProjectNull
public import Gases.FiberTracks

@[expose] public section
/-! Transporting a fixed tracking pair into an arbitrarily small
local holonomy box at late times. -/
noncomputable section
namespace Gases.AC
open MeasureTheory Set Real Topology Filter Surface Pole ODE
open Returns (width width_pos)
open scoped ENNReal NNReal

variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ ε B k : ℝ}
  {p v w x y : State} {N : ℕ}

def Follows (Φ : ℝ → State → State) (σ : ℝ) (x y : State) :=
  ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ s : ℝ in atTop,
    ‖Φ (σ*s) y - Φ (σ*s) x‖ ≤ A * exp (-(c*s))

lemma follows_of_tracks {γ : ℝ → State} {b : ℝ} (h : Tracks Φ σ b γ)
    {s : ℝ} (hs : s ∈ Icc 0 b) : Follows Φ σ (γ 0) (γ s) := by
  obtain ⟨c,C,T,hc,hC,H⟩ := h
  refine ⟨c,C*(|s|+1),hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  apply (H s hs 0 (left_mem_Icc.mpr (hs.1.trans hs.2)) t ht).trans
  rw [sub_zero]
  linarith [mul_pos hC (exp_pos (-(c*t)))]

lemma small_bound (g : GeometricConclusions F Φ) (h : Follows Φ σ x y) :
    ∃ i : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ j : ℕ, ‖Φ (σ*j) (Φ (σ*n) y) - Φ (σ*j) (Φ (σ*n) x)‖ ≤
        δ * exp (-4*width i*j) := by
  obtain ⟨c,A,hc,ha,H⟩ := h
  have W : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi⟩ := (W.eventually (gt_mem_nhds (show 0 < c/4 by positivity))).exists
  refine ⟨i,fun δ hδ => ?_⟩
  have tr : Tendsto (fun n : ℕ => A * exp (-(c*n))) atTop (𝓝 0) := by
    simpa using! (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul A
  obtain ⟨T,ht⟩ := eventually_atTop.1 H
  filter_upwards [tr.eventually (gt_mem_nhds hδ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)] with n hn hn' j
  have hj : 0 ≤ (j:ℝ) := by positivity
  rw [g.flow.action,g.flow.action,←mul_add]
  apply (ht (j+n) (by linarith)).trans
  rw [mul_add,neg_add,add_comm,exp_add,← mul_assoc]
  exact mul_le_mul hn.le (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le hδ.le

lemma late_reach (g : GeometricConclusions F Φ) (h : Follows Φ σ x y) :
    ∃ i : ℕ, ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in atTop,
      ∀ (w : State), proj N w = 0 → ∀ θ : ℝ, |θ| ≤ min r 1 →
        Reach Φ σ (width i) r (Φ (σ*n) x + w) (Φ θ (Φ (σ*n) y + w)) := by
  obtain ⟨i,hi⟩ := small_bound g h
  obtain ⟨L,hl,H⟩ := geodesic_unit_bounds g
  refine ⟨i,fun r hr => ?_⟩
  filter_upwards [hi (r/L) (by positivity)] with n hn w hw θ hθ
  refine ⟨θ,hθ.trans (min_le_left _ _),shift_track g ?_ hl
    (H θ (hθ.trans (min_le_right _ _))).1 (mul_div_cancel₀ _ hl.ne').le⟩
  intro j
  rw [flow_it g,translated g hw,translated g hw,add_sub_add_right_eq_sub]
  exact hn j

end Gases.AC
