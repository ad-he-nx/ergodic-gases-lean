module

public import Gases.AnalyticMechanical
public import Gases.AnalyticCriterion
public import Gases.AnalyticCone

@[expose] public section
/-! The analytic metric, its two potentials and its geometric criterion.
No approximation or stability hypothesis remains in `real_models`. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface Trig ODE
attribute [local irreducible] geoLog
variable {P : Scalar} {t e : ℝ}

theorem analytic_criterion (d : Data P t e) (hsize : size e ≤ 1)
    (hA : ∀ᶠ n in atTop, Approximant P t e n) :
    ∀ᶠ n in atTop, ∀ Φ, CompleteFlow (vector (geoLog P t e n) unitRate) Φ →
      Adaptive.Criterion (geoLog P t e n) Φ (marker e) :=
  criterion d hsize hA (visits d hsize hA) (cone d hsize hA)

theorem real_models (ht : Param t) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P, Data P t e ∧
      ∀ᶠ n in atTop, Approximant P t e n ∧ General.Symmetric (geoLog P t e n) ∧
        Analytic₂ (General.V (geoLog P t e n)) ∧ Analytic₂ (General.U (geoLog P t e n)) ∧
        IntervalProperties (General.V (geoLog P t e n)) ∧
        SquareProperties (General.U (geoLog P t e n)) ∧
        ∀ Φ, CompleteFlow (vector (geoLog P t e n) unitRate) Φ →
          Adaptive.Criterion (geoLog P t e n) Φ (marker e) := by
  filter_upwards [data_margin ht,Ioo_mem_nhdsGT zero_lt_one] with e h he
  obtain ⟨P,d,m,hm,md⟩ := h
  have hs : size e ≤ 1 := by unfold size; nlinarith [he.1,he.2]
  have hA := eventually_approximant d hm md
  refine ⟨P,d,?_⟩
  filter_upwards [hA,analytic_criterion d hs hA] with n hn hc
  exact ⟨hn,geoLog_symmetric hn,hn.real_interval,hn.real_square,hn.interval_properties,
    hn.square_properties,hc⟩

end Gases.Approx.Grid

