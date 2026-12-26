module

public import Gases.AdaptiveBase
public import Gases.Marked

@[expose] public section
/-! Regular marked return times for the lifted geodesic flow. -/
noncomputable section
namespace Gases.Adaptive
open Set Real Pole ODE Topology MeasureTheory Filter Surface

variable [Mask] {N : ℕ} {Φ : ℝ → State → State} {F : ℝ → ℝ → ℝ} {σ k : ℝ}

local instance ratesCirc : Fact (0 < 2*π) := ⟨by positivity⟩

def gateOn (F : ℝ → ℝ → ℝ) (N : ℕ) (x : Bundle N) :=
  gate F (representative N x)

lemma gate_proj (g : Geo F Φ) (N : ℕ) (p : State) :
    gateOn F N (proj N p) = gate F p := g.deck.compatible (proj_rep _)

lemma gateOn_cont (g : Geo F Φ) (N : ℕ) : Continuous (gateOn F N) := by
  apply (proj_quot N).continuous_iff.mpr
  simp only [Function.comp_def,gate_proj g]
  exact g.continuous

omit [Mask] in
lemma curvature_proj (d : General.Symmetric F) (N : ℕ) (p : State) :
    gaussianOn F N (proj N p) = asMap (gaussian F) p.1 :=
  (symmetric_deck d).compatible (proj_rep _)

lemma ordered (d : General.Symmetric F) (g : Geo F Φ) (N : ℕ) (dir : σ^2 = 1)
    (x : Bundle N) (J D : ℝ → ℝ)
    (eq : ∀ s, BG.Field (fun r => gaussianOn F N (descend N Φ (σ*r) x)) J D s) :
    Marked.Ordered (fun r => gateOn F N (descend N Φ (σ*r) x)) J D := by
  obtain ⟨p,rfl⟩ := proj_onto N x
  simp only [proj_flow g.periods g.flow.toCompleteFlow,curvature_proj d,gate_proj g] at eq ⊢
  exact g.inc p σ dir J D eq

theorem typical_rates [Fact (0 < side N)] (d : General.Symmetric F) (hk : 0 < k)
    (g : Geo F Φ) (dir : σ^2 = 1) :
    ∀ᵐ x ∂geoVolume F k N, x ∈ sectionOn F N →
      ∀ p : State, proj N p = x →
        ∃ h c S, Marked.Regular (orbitK F Φ p σ) (orbitU F Φ p σ) h c S := by
  haveI : IsFiniteMeasure (geoVolume F k N) :=
    Dynamics.weighted_finite (General.density_cont d k N) (density_pos _ hk)
  have bd (x : Bundle N) (_ : gateOn F N x < 0) : gaussianOn F N x ≤ gateOn F N x :=
    le_max_right _ _
  filter_upwards [Marked.regular_schedule (g.action N) (g.preserves N k hk σ)
      (gateOn_cont g N) bd (ordered d g N dir)] with x hx ho p hp
  subst x
  rw [gate_proj g] at hx
  have hr := hx ((g.preimage N p).mp ho)
  simpa only [proj_flow g.periods g.flow.toCompleteFlow,curvature_proj d,gate_proj g,
    orbitK,orbitU] using! hr

end Gases.Adaptive
