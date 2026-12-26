module

public import Gases.AdaptCrossHopf
public import Gases.AdaptCover
public import Gases.AdaptNull
public import Gases.GasInstances

@[expose] public section
/-! The Burns–Gerber argument for a marked open set. The invariant
measure is weighted by the conformal density. Recurrence, the cone
estimates and local crossings give accessibility on the marked set. -/
noncomputable section
namespace Gases.Adaptive
open Set Real Pole ODE Topology MeasureTheory Filter Surface Dynamics
variable {N : ℕ} {F : ℝ → ℝ → ℝ} {k : ℝ} {Φ : ℝ → State → State}
local instance markedCirc : Fact (0 < 2*π) := ⟨by positivity⟩

theorem accessible [Mask] [Fact (0 < side N)] (d : General.Symmetric F) (hk : 0 < k)
    (g : Geo F Φ) :
    Hopf.Accessible (geoVolume F k N) (descend N Φ) (sectionOn F N) := by
  apply accessible_of_ac d hk g
  · intro G hm hg hi
    have hz : spaceVol {p | proj N p ∉ G} = 0 :=
      ae_iff.mp ((General.geo_ae_iff d hk (A := fun x => x ∈ G) hm).mp hg)
    exact stable_sides g (covering (N := N) d hk g (show (1:ℝ)^2=1 by norm_num)) hz hi
  · exact avoids g (covering (N := N) d hk g (show (-1:ℝ)^2=1 by norm_num))

/-- A marked exterior satisfying the Jacobi monotonicity and visitation
conditions suffices for geodesic ergodicity on the common cover. -/
theorem ergodic {M : State → ℝ} (d : General.Symmetric F)
    (f : TangentFlow (vector F unitRate) Φ) (h : Criterion F Φ M) :
    SetErgodic (geoVolume F pairK 2) (descend 2 Φ) := by
  letI : Mask := ⟨M⟩
  have g : Geo F Φ := geo d f h
  exact ergodic_of_access d g h (accessible d pair_pos g)

theorem gas {M : State → ℝ} (d : General.Symmetric F)
    (iv : IntervalProperties (General.V F)) (sq : SquareProperties (General.U F))
    (crit : ∀ Φ, CompleteFlow (vector F unitRate) Φ → Criterion F Φ M) :
    General.Gas F := by
  obtain ⟨Φ,f⟩ := General.lifted_flow d unit_smooth
  have g := tangent_flow (General.deck_vector d unitRate) (vector_smooth d.smooth unit_smooth) f
  exact General.transfer d iv sq g (ergodic d g (crit Φ f))

end Gases.Adaptive
