module

public import Gases.AnalyticResult
public import Gases.MarkedBurnsGerber

@[expose] public section
/-! Theorem 1 of Henriksson, *Ergodic two-particle gases with smooth
repulsive interactions*. Each occurrence of `General.Gas` includes the
two actual physical flows, their normalized microcanonical measures
and ergodicity. The only parameter hypothesis is the closed interval. -/
noncomputable section
namespace Gases
open Real Set Filter Topology MeasureTheory Surface
open Approx (Analytic₂ Approximant geoLog)
attribute [local irreducible] geoLog

/-- At every sufficiently small positive scale we obtain a smooth metric
and a sequence of real analytic approximants. Each sufficiently late
approximant works simultaneously for the interval and the square. -/
theorem theorem_one {t : ℝ} (ht : -3/5 ≤ t ∧ t ≤ 27/64) :
    (∀ x, AnalyticAt ℝ W x) ∧
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P : ℝ → ℝ → ℝ,
      Data P t e ∧ MetricProperties P t e ∧
      IntervalProperties (V P t e) ∧ SquareProperties (U P t e) ∧
      General.Gas (metricLog P t e) ∧
      ∀ᶠ n in atTop, Approximant P t e n ∧
        Analytic₂ (General.V (geoLog P t e n)) ∧
        Analytic₂ (General.U (geoLog P t e n)) ∧
        General.Gas (geoLog P t e n) := by
  refine ⟨Approx.wall_analytic,?_⟩
  filter_upwards [Approx.Grid.real_models ht] with e h
  obtain ⟨P,d,H⟩ := h
  refine ⟨P,d,metric_properties d,interval_properties d,square_properties d,smooth_instance d,?_⟩
  filter_upwards [H] with n hn
  obtain ⟨a,sym,va,ua,iv,sq,crit⟩ := hn
  exact ⟨a,va,ua,Adaptive.gas sym iv sq crit⟩

end Gases
