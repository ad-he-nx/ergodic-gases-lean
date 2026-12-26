module

public import Gases.Models

public import Gases.DistinctModels
public import Gases.RegularShell
public import Gases.GeneralJoint

@[expose] public section
/-! A statement in physical coordinates. The two maps in `Realized`
act on the energy shells themselves. No input from Riemannian geometry
or from ergodic theory is required from the caller of the theorem. -/
noncomputable section
namespace Gases.General
open Set Real Surface MeasureTheory Filter Dynamics Micro Mechanics
open Cap (Path)
open scoped ENNReal

/- At a collision the state carries the outgoing velocity. -/

/- Exact properties of the physical Hamiltonians, including the
exceptional set of momenta for the periodic square. -/

theorem Gas.realized {F : ℝ → ℝ → ℝ} (g : Gas F) : Realized F := by
  obtain ⟨_,_,_,d,m,c⟩ := g
  exact ⟨intervalMotion d m.interval,squareMotion d m.square,c.interval,c.square,
    regular_energies F,c.interval_action,c.square_action,interval_joint d m.interval,
    square_joint d m.square,c.interval_probability,c.square_probability,c.ergodic.1,
    c.square_invariant,c.ergodic.2,c.momentum_ae,c.reflections,c.interior,c.regular,
    c.finite_contacts,c.particles,c.interval_disintegration,c.square_disintegration⟩

end Gases.General

namespace Gases
open Real Set Filter Topology Surface
open Approx (Analytic₂ geoLog)
attribute [local irreducible] geoLog

/-- The two models in Theorem 1, with jointly measurable flows on the
physical energy levels. The arbitrary bound M distinguishes the families. -/
theorem theorem_one_physical {t : ℝ} (ht : -3/5 ≤ t ∧ t ≤ 27/64) :
    (∀ x, AnalyticAt ℝ W x) ∧
    ∀ M : ℝ, ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P : ℝ → ℝ → ℝ,
      Data P t e ∧ General.Realized (metricLog P t e) ∧
      V P t e π 0 < -M ∧ U P t e (π/2) (π/2) < -M ∧
      ∀ᶠ n in atTop, Analytic₂ (General.V (geoLog P t e n)) ∧
        Analytic₂ (General.U (geoLog P t e n)) ∧ General.Realized (geoLog P t e n) ∧
        General.V (geoLog P t e n) π 0 < -M ∧ General.U (geoLog P t e n) (π/2) (π/2) < -M := by
  refine ⟨Approx.wall_analytic,fun M => ?_⟩
  filter_upwards [theorem_one_family ht M] with e h
  obtain ⟨P,d,sm,v,u,H⟩ := h
  refine ⟨P,d,sm.realized,v,u,?_⟩
  filter_upwards [H] with n hn
  obtain ⟨va,ua,an,deep⟩ := hn
  exact ⟨va,ua,an.realized,deep⟩

end Gases
