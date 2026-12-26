module

public import Gases.AnalyticOrbit
public import Gases.AdaptiveBase

@[expose] public section
/-! Applying the marked criterion to the analytic approximants. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface ODE MeasureTheory
variable {e t : ℝ} {P F : Scalar} {Φ : ℝ → State → State} {n : ℕ}

lemma geoLog_symmetric (ha : Approximant P t e n) : General.Symmetric (geoLog P t e n) := by
  refine ⟨geoLog_reg ha,geoLog_x ha,geoLog_y ha,?_,?_,?_⟩
  · intro x y
    simp only [geoLog,logarithm,ha.forces.symmetric.even]
  · intro x y
    simp only [geoLog,logarithm,ha.forces.symmetric.even₂]
  intro p
  simp only [asMap,geoLog,logarithm,dxπ,Prod.fst_add,Prod.snd_add,ha.forces.symmetric.shift]

lemma criterion_of_visits (d : Data P t e)
    (hf : Smooth₂ F) (hp : Deck (vector F unitRate))
    (g : CompleteFlow (vector F unitRate) Φ)
    (hn : ∀ p : Point, (∀ j, 1 + width e ≤ rad e j p) → gaussian F p.1 p.2 < 0)
    (hv : ∀ q : Cap.Path, (∀ τ, Geodesic F q τ) →
      (∀ j, rad e j (locPath q 0) ≠ 1) → ∃ τ, outside e (locPath q τ))
    (hc : ∀ (q : Cap.Path) (J D : ℝ → ℝ) (a b : ℝ), a < b → (∀ τ, Geodesic F q τ) →
      (∀ τ ∈ Icc a b, BG.Field (curvatureAlong F q) J D τ) →
      outside e (locPath q a) → outside e (locPath q b) → J a * D a ≤ J b * D b) :
    Adaptive.Criterion F Φ (marker e) := by
  have E : proj 2 '' {p | marker e p < 0} = exteriorSet e 2 := by
    simp only [marker_neg d,exteriorSet]
  refine ⟨marker_cont e,marker_deck e,fun p h => hn p.1 (fun j => ((marker_neg d p).mp h j).le),
    E.symm ▸ exterior_path d 2,E.symm ▸ visits_ae d hf hp g hv 2 pairK,?_⟩
  intro p σ sq J D eq a b ab ha hb
  exact hc _ J D a b ab (actual_geo hf g p sq) (fun τ _ => eq τ)
    ((marker_neg d _).mp ha) ((marker_neg d _).mp hb)

theorem criterion (d : Data P t e) (hsize : size e ≤ 1) (hA : ∀ᶠ n in atTop, Approximant P t e n)
    (hv : ∀ᶠ n in atTop, ∀ q : Cap.Path, (∀ τ, Geodesic (geoLog P t e n) q τ) →
      (∀ j, rad e j (locPath q 0) ≠ 1) → ∃ τ, outside e (locPath q τ))
    (hc : ∀ᶠ n in atTop, ∀ (q : Cap.Path) (J D : ℝ → ℝ) (a b : ℝ), a < b →
      (∀ τ, Geodesic (geoLog P t e n) q τ) →
      (∀ τ ∈ Icc a b, BG.Field (curvatureAlong (geoLog P t e n) q) J D τ) →
      outside e (locPath q a) → outside e (locPath q b) → J a * D a ≤ J b * D b) :
    ∀ᶠ n in atTop, ∀ Φ, CompleteFlow (vector (geoLog P t e n) unitRate) Φ →
      Adaptive.Criterion (geoLog P t e n) Φ (marker e) := by
  filter_upwards [hA,exterior d hsize hA,hv,hc] with n ha hn h₁ h₂ Φ g
  exact criterion_of_visits d (geoLog_reg ha) (geoLog_deck ha unitRate) g hn h₁ h₂

end Gases.Approx.Grid
