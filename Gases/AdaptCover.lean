module

public import Gases.AdaptReady

@[expose] public section
/-! Every sufficiently late transfer of a tracking pair is covered
by a controlled relation at a marked recurrent base. -/
noncomputable section
namespace Gases.Adaptive
open MeasureTheory Set Real Topology Filter Surface Pole ODE Metric AC
open Returns (width width_pos)
open scoped ENNReal NNReal

variable [Mask] {Φ : ℝ → State → State} {F : ℝ → ℝ → ℝ} {σ ε B k : ℝ}
  {p v w x y : State} {N : ℕ}

lemma small_bound (g : Geo F Φ) (h : Follows Φ σ x y) :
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

lemma late_reach (g : Geo F Φ) (h : Follows Φ σ x y) :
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

local instance finalCirc : Fact (0 < 2*π) := ⟨by positivity⟩

theorem covering [Fact (0 < side N)] (d : General.Symmetric F) (hk : 0 < k)
    (g : Geo F Φ) (dir : σ^2 = 1) :
    HasCover F Φ σ k N := by
  have H (i j : ℕ) := reach_control g dir (width_pos i) (show 1 ≤ (j:ℝ)+1 by simp)
  choose r C hr hc h using H
  refine ⟨fun i j x y => Ready F Φ σ (width i) (j+1) x ∧
      Reach Φ σ (width i) (r i j) x y,fun i j => ⟨C i j,hc i j,h i j⟩,?_⟩
  intro A hA
  have ev (i j) := every_iterate (N := N) g hk σ (hA i j)
  have f (i) := ae_all_iff.mpr (ev i)
  filter_upwards [returns_ready d hk g dir,ae_all_iff.mpr f] with x hx ox ho p hp y hy
  obtain ⟨i,hi⟩ := late_reach (N := N) g hy
  obtain ⟨j,hj⟩ := hx ho i
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hi (r i j) (hr i j))
  obtain ⟨n,nt,q,eq,hq⟩ := hj T
  have eq' : proj N q = proj N (Φ (σ*n) p) := by
    rw [eq,← hp,proj_flow g.periods g.flow.toCompleteFlow]
  have hw : q-Φ (σ*n) p ∈ Surface.lattice N :=
    (proj_sub N _ _).trans (sub_eq_zero.mpr eq')
  let w : Surface.lattice N := ⟨_,hw⟩
  have e : transfer Φ σ n w p = q := add_sub_cancel _ _
  refine ⟨i,j,n,w,min (r i j) 1,lt_min (hr i j) one_pos,?_,?_⟩
  · rw [e]
    exact ox i j n q eq
  · intro θ hθ
    exact ⟨e.symm ▸ hq,hT n nt w w.property θ hθ⟩

end Gases.Adaptive
