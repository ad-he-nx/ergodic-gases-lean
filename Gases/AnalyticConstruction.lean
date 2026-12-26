module

public import Gases.AnalyticSequence

@[expose] public section
/-! An explicit interpolation proof for Section 5. We use a lattice formula
specific to the two circles, followed by normalized trigonometric averaging.
All conclusions here are about the potentials and conformal factors. -/
noncomputable section
namespace Gases.Approx
open Real Set Filter Topology Pole Surface Trig Grid
open scoped ContDiff
set_option maxHeartbeats 600000
variable {P : Scalar} {e t m δ : ℝ}

/-- The exact analytic output for each sufficiently large index. The equality
of second jets includes all Cartesian directions, on each lift of the circles. -/
structure Approximant (P : Scalar) (t e : ℝ) (n : ℕ) : Prop where
  analyticQuotient : Analytic₂ (quotient P t e n)
  analyticFactor : Analytic₂ (candidate P t e n)
  analyticWall : ∀ x, AnalyticAt ℝ W x
  analyticInterval : Analytic₂ (wallModel (candidate P t e n))
  analyticSquare : Analytic₂ (squareModel (candidate P t e n))
  forces : Forces (candidate P t e n)
  matching : ∀ p : Point, cos p.1 * cos p.2 < 0 → radius e p.1 p.2 = 1/4 →
    Match (flat (quotient P t e n)) (flat (extend P t e)) p ∧
    Match (flat (candidate P t e n)) (flat (A P t e)) p
  interval : ∀ x y, W x + W y + wallModel (candidate P t e n) x y =
    -candidate P t e n x y
  square : ∀ z w, squareModel (candidate P t e n) z w =
    -candidate P t e n (z+w) (z-w)

theorem eventually_approximant (d : Data P t e) (hm : 0 < m) (md : TieMargin P m) :
    ∀ᶠ n in atTop, Approximant P t e n := by
  obtain ⟨δ,hd,hδ⟩ := stability d hm md
  filter_upwards [small_quotient d hd] with n hn
  have ha := candidate_analytic d n
  refine ⟨quotient_analytic d n,ha,wall_analytic,wallModel_analytic ha,squareModel_analytic ha,
    ?_,fun _ h hr => match_circles d (smoothRest_analytic d n).smooth h hr,?_,fun _ _ => rfl⟩
  · rw [candidate,rebuild_eq d]; exact hδ _ hn
  intro x y
  unfold wallModel; ring

/-- Uniform closeness at every fixed derivative order, in particular k = 6.
The approximants use the same sequence on the base and finite covers. -/
theorem analytic_construction (ht : Param t) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P, Data P t e ∧ MetricProperties P t e ∧
      Smooth₂ (extend P t e) ∧ Symmetric (extend P t e) ∧
      rebuild t (extend P t e) = A P t e ∧
      ∀ k : ℕ, ∀ δ > 0, ∀ᶠ n in atTop, Approximant P t e n ∧
        Close k δ (quotient P t e n) (extend P t e) ∧
        Close k δ (candidate P t e n) (A P t e) := by
  filter_upwards [data_margin ht] with e h
  obtain ⟨P,d,m,hm,md⟩ := h
  refine ⟨P,d,metric_properties d,extend_smooth d,extend_symm d,rebuild_extend d,?_⟩
  intro k δ hd
  exact (eventually_approximant d hm md).and ((close_quotient d k hd).and (close_candidate d k hd))

/-- The order explicitly requested in the paper. -/
theorem analytic_six (ht : Param t) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P, Data P t e ∧ MetricProperties P t e ∧
      ∀ δ > 0, ∃ n : ℕ, Approximant P t e n ∧
        Close 6 δ (quotient P t e n) (extend P t e) ∧ Close 6 δ (candidate P t e n) (A P t e) := by
  filter_upwards [analytic_construction ht] with e h
  obtain ⟨P,d,hP,_,_,_,hc⟩ := h
  exact ⟨P,d,hP,fun δ hd => (hc 6 δ hd).exists⟩

end Gases.Approx

