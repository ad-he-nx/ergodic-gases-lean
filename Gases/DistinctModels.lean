module

public import Gases.TheoremOne
public import Gases.AnalyticDepth

@[expose] public section
/-! Nontriviality of the families in the main theorem. The depth
test uses one fixed configuration of each physical model. -/
noncomputable section
namespace Gases
open Real Set Filter Topology Surface
open Approx (Analytic₂ geoLog)
attribute [local irreducible] geoLog

/-- For each parameter, the values of both interactions can be made
arbitrarily negative at fixed points in the two configuration spaces. -/
theorem theorem_one_family {t : ℝ} (ht : -3/5 ≤ t ∧ t ≤ 27/64) (M : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P : ℝ → ℝ → ℝ,
      Data P t e ∧ General.Gas (metricLog P t e) ∧
      V P t e π 0 < -M ∧ U P t e (π/2) (π/2) < -M ∧
      ∀ᶠ n in atTop, Analytic₂ (General.V (geoLog P t e n)) ∧
        Analytic₂ (General.U (geoLog P t e n)) ∧ General.Gas (geoLog P t e n) ∧
        General.V (geoLog P t e n) π 0 < -M ∧ General.U (geoLog P t e n) (π/2) (π/2) < -M := by
  filter_upwards [(theorem_one ht).2,Approx.depth t M] with e h k
  obtain ⟨P,d,_,_,_,sm,H⟩ := h
  obtain ⟨_,v,u,K⟩ := k P d
  refine ⟨P,d,sm,v,u,?_⟩
  filter_upwards [H,K] with n hn kn
  exact ⟨hn.2.1,hn.2.2.1,hn.2.2.2,kn.2 hn.1⟩

end Gases
