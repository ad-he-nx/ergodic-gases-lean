module

public import Gases.Bridge
public import Gases.Boundary

@[expose] public section
/-! The saturation of the negative-curvature region for a family of
complete geodesics with absolutely continuous initial positions. -/
noncomputable section
namespace Gases.Surface
open Set Real MeasureTheory Pole
open Cap (Path)
variable {P : ℝ → ℝ → ℝ} {e t : ℝ} {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem negative_visit (d : Data P t e) {q : Path}
    (g : ∀ z, Geodesic (metricLog P t e) q z) (hn : radius e (q.x 0) (q.y 0) ≠ 1/4) :
    ∃ z, curvatureAlong (metricLog P t e) q z < 0 := by
  by_contra! h
  have H := (confined_orbit d g h 0).1
  rw [folded_s] at H
  exact hn (by linarith)

theorem ae_negative_visit (d : Data P t e) (q : X → Path)
    (g : ∀ x z, Geodesic (metricLog P t e) (q x) z)
    (pos : MeasureTheory.QuasiMeasurePreserving (fun x => ((q x).x 0,(q x).y 0))
      μ ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    ∀ᵐ x ∂μ, ∃ z, curvatureAlong (metricLog P t e) (q x) z < 0 := by
  filter_upwards [pos.ae (boundary_null d.scale.1)] with x hx using negative_visit d (g x) hx

end Gases.Surface
