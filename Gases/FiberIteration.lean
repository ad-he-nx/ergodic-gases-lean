module

public import Gases.FiberInitial

@[expose] public section
/-! Continuation over arbitrarily many returns to one negative-curvature
ball. The terminal short arcs need a common regularity block. All earlier
returns are only required to be in the inner half of the same ball. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter MeasureTheory

variable {F P : ℝ → ℝ → ℝ} {e t : ℝ} {Φ : ℝ → State → State}
  {p x y : State} {d h ε α r T L C c R₀ : ℝ} {N : ℕ}

lemma PushedPair.mono {L' : ℝ} (H : PushedPair F Φ p d h r L x) (le : L' ≤ L) :
    PushedPair F Φ p d h r L' x := by
  obtain ⟨b,c,γ,V,δ,W,s,t,hγ,hδ,o,h₁,h₂⟩ := H
  exact ⟨b,c,γ,V,δ,W,{s with length := le.trans s.length},{t with length := le.trans t.length},
    hγ,hδ,o,h₁,h₂⟩

lemma PushedPair.pull (D : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (a : Narrow (metricLog P t e) Φ p h α ε r) (dir : d^2 = 1) (ht : 1 ≤ T)
    (hx : x ∈ closedBall p (r/2)) (hy : proj N (Φ (d*T) x) = proj N y)
    (s : PushedPair (metricLog P t e) Φ p d h r L y) :
    PushedPair (metricLog P t e) Φ p d h r (min (exp (h*h)*L) (α*(r/2))) x := by
  let w := x - Φ (-(d*T)) y
  have eq : Φ (-(d*T)) y + w = x := add_sub_cancel _ _
  have E : proj N (Φ (-(d*T)) y) = proj N x := by
    rw [←proj_flow g.periods g.flow.toCompleteFlow,←hy,proj_flow g.periods g.flow.toCompleteFlow,
      g.flow.action,neg_add_cancel,g.flow.start]
  have hw : proj N w = 0 := by
    have H := proj_add N (Φ (-(d*T)) y) w
    rw [eq,E] at H
    exact add_left_cancel (H.symm.trans (add_zero _).symm)
  obtain ⟨b,c,γ,V,δ,W,A,B,hγ,hδ,o,h₁,h₂⟩ := s
  have e₁ : pullArc Φ d T w γ 0 = x := by rw [pullArc,hγ,eq]
  have e₂ : pullArc Φ d T w δ 0 = x := by rw [pullArc,hδ,eq]
  obtain ⟨b',hb',A'⟩ := A.pull D g a dir ht hw (e₁.symm ▸ hx)
  obtain ⟨c',hc',B'⟩ := B.pull D g a dir ht hw (e₂.symm ▸ hx)
  refine ⟨b',c',_,_,_,_,A',B',e₁,e₂,?_,h₁.pull g hb'.2 T hw,h₂.pull g hc'.2 T hw⟩
  simp only [pullTangent,hγ,hδ,o,liftT,map_neg]

lemma pull_back_chain (D : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (a : Narrow (metricLog P t e) Φ p h α ε r) (dir : d^2 = 1)
    (n : ℕ) (x : ℕ → State) (near : ∀ i ≤ n, x i ∈ closedBall p (r/2))
    (steps : ∀ i < n, ∃ T : ℝ, 1 ≤ T ∧ proj N (Φ (d*T) (x i)) = proj N (x (i+1)))
    (s : PushedPair (metricLog P t e) Φ p d h r L (x n)) :
    PushedPair (metricLog P t e) Φ p d h r
      (min (exp (h*h)^n * L) (α*(r/2))) (x 0) := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,one_mul]
    exact s.mono (min_le_left _ _)
  | succ n ih =>
    obtain ⟨T,ht,eq⟩ := steps 0 (Nat.zero_lt_succ _)
    have H := ih (fun i => x (i+1)) (fun i hi => near _ (Nat.succ_le_succ hi))
      (fun i hi => steps _ (Nat.succ_lt_succ hi)) s
    have hu : 1 ≤ exp (h*h) := one_le_exp_iff.mpr (mul_self_nonneg _)
    have Q := H.pull D g a dir ht (near 0 (Nat.zero_le _)) eq
    refine Q.mono ?_
    have hb : 0 ≤ α*(r/2) := mul_nonneg a.margin.1.le (half_pos a.radius).le
    rw [mul_min_of_nonneg _ _ (exp_pos _).le,pow_succ',mul_assoc]
    exact le_min (le_min (min_le_left _ _)
      ((min_le_right _ _).trans (le_mul_of_one_le_left hb hu))) (min_le_right _ _)

theorem uniform_pushed_pairs (D : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (a : Narrow (metricLog P t e) Φ p h α ε r) (dir : d^2 = 1)
    (hR : 0 < R₀) (_hc : 0 < c) (hC : 0 < C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x : ℕ → State,
      (∀ i ≤ n, x i ∈ closedBall p (r/2)) →
      (∀ i < n, ∃ T : ℝ, 1 ≤ T ∧ proj N (Φ (d*T) (x i)) = proj N (x (i+1))) →
      ArcStart (metricLog P t e) Φ d (x n) R₀ c C →
      PushedPair (metricLog P t e) Φ p d h r (α*(r/2)) (x 0) := by
  obtain ⟨L,hL,init⟩ := initial_pairs g a dir hR c hC
  have hh : 1 < exp (h*h) := one_lt_exp_iff.mpr (mul_pos a.width.1 a.width.1)
  obtain ⟨n₀,hn₀⟩ := pow_unbounded_of_one_lt (α*(r/2)/L) hh
  refine ⟨n₀,fun n hn x near steps s => ?_⟩
  have H := pull_back_chain D g a dir n x near steps (init _ (near n le_rfl) s)
  have he : α*(r/2) ≤ exp (h*h)^n * L :=
    (div_le_iff₀ hL).mp (hn₀.le.trans (pow_le_pow_right₀ hh.le hn))
  rwa [min_eq_right he] at H

end Gases.Surface
