module

public import Gases.Windows
public import Gases.Expansion

@[expose] public section
/-! Quantitative cone estimates for the actual geodesic flow on the
lift. All statements apply to every representative of a typical point. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
open Cap (Path)
open Returns (window width)
variable {N : ℕ} {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ k : ℝ}

local instance lyapCirc : Fact (0 < 2*π) := ⟨by positivity⟩

def orbitK (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p : State) (σ s : ℝ) :=
  asMap (gaussian F) (Φ (σ*s) p).1

def transJ (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p v : State) (σ s : ℝ) :=
  J F (Φ (σ*s) p) (liftT Φ p v (σ*s))

def transD (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p v : State) (σ s : ℝ) :=
  σ * R F (Φ (σ*s) p) (liftT Φ p v (σ*s))

lemma actual_field (h : Smooth₂ F) (g : TangentFlow (vector F unitRate) Φ)
    (p v : State) (dir : σ^2 = 1) (s : ℝ) :
    BG.Field (orbitK F Φ p σ) (transJ F Φ p v σ) (transD F Φ p v σ) s := by
  have ds : HasDerivAt (fun z => σ*z) σ s := by
    simpa using! (hasDerivAt_id' s).const_mul σ
  have dj := d_J h (g.motion p (σ*s)) (t_motion h g p v (σ*s))
  have dr := d_R h (g.motion p (σ*s)) (t_motion h g p v (σ*s))
  constructor
  · convert! dj.comp s ds using 1
    exact mul_comm _ _
  · convert! (dr.comp s ds).const_mul σ using 1
    simp only [orbitK,transJ,asMap]
    ring_nf
    simp [dir]

lemma curvature_bound (d : Data P t e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Φ : ℝ → State → State) (p : State) (σ s : ℝ),
      |1-orbitK (metricLog P t e) Φ p σ s| ≤ C := by
  obtain ⟨C,hC⟩ := (curvature_deck d).bounded
    ((gaussian_continuous (log_smooth d)).comp continuous_fst)
  refine ⟨1+C,by positivity,fun Φ p σ s => ?_⟩
  have H := hC (Φ (σ*s) p)
  rw [Real.norm_eq_abs] at H
  exact (abs_sub _ _).trans (add_le_add (by simp) H)

lemma actual_geo (h : Smooth₂ F) (g : CompleteFlow (vector F unitRate) Φ)
    (p : State) (dir : σ^2 = 1) :
    ∀ z, Geodesic F (directed σ (ray F unitRate (fun r => Φ r p))) z :=
  directed_geodesic dir (fun s => is_geodesic h (g.motion p s))

lemma orbit_proj (d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (N : ℕ) (p : State) (σ s : ℝ) :
    gaussianOn (metricLog P t e) N (descend N Φ (σ*s) (proj N p)) =
      orbitK (metricLog P t e) Φ p σ s := by
  rw [proj_flow g.periods g.flow.toCompleteFlow,gaussian_proj d]
  rfl

end Gases.Surface
