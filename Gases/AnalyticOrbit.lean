module

public import Gases.AnalyticRegion
public import Gases.TorusCone

@[expose] public section
/-! Almost-everywhere saturation from escape off the two circles. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface ODE MeasureTheory
variable {e t : ℝ} {P F : Scalar} {Φ : ℝ → State → State} {n : ℕ}

lemma geoLog_x (ha : Approximant P t e n) :
    Function.Periodic (asMap (geoLog P t e n)) Surface.px := by
  intro p
  simp only [asMap,geoLog,logarithm,Surface.px,Prod.fst_add,Prod.snd_add,add_zero,
    ha.forces.symmetric.period]

lemma geoLog_y (ha : Approximant P t e n) :
    Function.Periodic (asMap (geoLog P t e n)) Surface.py := by
  intro p
  simp only [asMap,geoLog,logarithm,Surface.py,Prod.fst_add,Prod.snd_add,add_zero]
  rw [ha.forces.symmetric.swap,ha.forces.symmetric.period,ha.forces.symmetric.swap]

lemma geoLog_deck (ha : Approximant P t e n) (w : ℝ → ℝ) :
    Deck (vector (geoLog P t e n) w) := by
  refine ⟨vector_period (geoLog_reg ha) _ (geoLog_x ha),
    vector_period (geoLog_reg ha) _ (geoLog_y ha),fun z => ?_⟩
  simp [vector,turn]

lemma circles_null (d : Data P t e) : ∀ᵐ p ∂spaceVol, ∀ j, rad e j p.1 ≠ 1 := by
  have ha : ∀ᵐ p ∂spaceVol, radius e p.1.1 p.1.2 ≠ 1/4 :=
    Measure.quasiMeasurePreserving_fst.ae (boundary_null d.scale.1)
  filter_upwards [ha] with p hp j hj
  apply hp
  linarith [(zone_fold d (show rad e j p.1 < 2 by linarith)).2]

theorem visits_ae (d : Data P t e) (hf : Smooth₂ F) (hp : Deck (vector F unitRate))
    (g : CompleteFlow (vector F unitRate) Φ)
    (h : ∀ q : Cap.Path, (∀ τ, Geodesic F q τ) →
      (∀ j, rad e j (locPath q 0) ≠ 1) → ∃ τ, outside e (locPath q τ))
    (N : ℕ) (k : ℝ) :
    ∀ᵐ x ∂geoVolume F k N, ∃ s, descend N Φ s x ∈ exteriorSet e N := by
  have act := action_descend hp g N
  have op : IsOpen {x | ∃ s, descend N Φ s x ∈ exteriorSet e N} := by
    rw [setOf_exists]
    exact isOpen_iUnion (fun s => (exterior_open d N).preimage (Dynamics.TorusAction.atTime act s))
  refine Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le ?_
  apply (ae_map_iff (proj_cont N).measurable.aemeasurable op.measurableSet).mpr
  filter_upwards [ae_restrict_of_ae (circles_null d)] with p hx
  let q := ray F unitRate (fun r => Φ r p)
  have he : ∀ j, rad e j (locPath q 0) ≠ 1 := by simpa [q,ray,locPath,g.start] using! hx
  have hg (z : ℝ) : Geodesic F q z := is_geodesic hf (g.motion p z)
  obtain ⟨s,hs⟩ := h q hg he
  refine ⟨s,?_⟩
  rw [proj_flow hp g]
  exact ⟨Φ s p,hs,rfl⟩

end Gases.Approx.Grid
