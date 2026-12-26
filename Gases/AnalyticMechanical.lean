module

public import Gases.AnalyticLogMetric
public import Gases.GeneralMechanics

@[expose] public section
/-! Identification of the analytic approximants with the potentials in
the Hamiltonian transfer theorems. -/
noncomputable section
attribute [local irreducible] Gases.Approx.geoLog
namespace Gases.Approx.Approximant
open Pole Surface Trig
variable {P : Scalar} {t e : ℝ} {n : ℕ} (h : Approximant P t e n)
include h

theorem factor : General.A (geoLog P t e n) = candidate P t e n :=
  funext fun x => funext (geoLog_exp h x)

theorem wallEq : General.V (geoLog P t e n) = wallModel (candidate P t e n) := by
  rw [← h.factor]
  rfl

theorem squareEq : General.U (geoLog P t e n) = squareModel (candidate P t e n) := by
  rw [← h.factor]
  rfl

theorem interval_properties : IntervalProperties (General.V (geoLog P t e n)) := by
  rw [h.wallEq]
  exact h.forces.interval

theorem square_properties : SquareProperties (General.U (geoLog P t e n)) := by
  rw [h.squareEq]
  exact h.forces.square

theorem real_interval : Analytic₂ (General.V (geoLog P t e n)) := by
  rw [h.wallEq]
  exact h.analyticInterval

theorem real_square : Analytic₂ (General.U (geoLog P t e n)) := by
  rw [h.squareEq]
  exact h.analyticSquare

end Gases.Approx.Approximant

