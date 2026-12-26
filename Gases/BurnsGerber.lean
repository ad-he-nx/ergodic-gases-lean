module

public import Gases.CrossHopf
public import Gases.ReachBlocks
public import Gases.StableAC
public import Gases.UnstableAC
public import Gases.DisintegrFlow

@[expose] public section
/-! Discharge the local crossing obligation and deduce actual
set ergodicity of both microcanonical flows. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter Dynamics
variable {N : ℕ} {P : ℝ → ℝ → ℝ} {e t k : ℝ} {Φ I S : ℝ → State → State}

local instance bgCirc : Fact (0 < 2*π) := ⟨by positivity⟩

theorem accessible [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : GeometricConclusions (metricLog P t e) Φ) :
    Hopf.Accessible (geoVolume (metricLog P t e) k N) (descend N Φ)
      (exterior (metricLog P t e) N) := by
  apply accessible_of_ac d hk g
  · intro G hm hg hi
    have hz : spaceVol {p | proj N p ∉ G} = 0 :=
      ae_iff.mp ((geo_ae_iff d hk (A := fun x => x ∈ G) hm).mp hg)
    exact AC.stable_sides g (AC.covering (N := N) d hk g (show (1:ℝ)^2=1 by norm_num)) hz hi
  · exact AC.avoids g (AC.covering (N := N) d hk g (show (-1:ℝ)^2=1 by norm_num))

theorem geodesic_ergodic [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : CompleteFlow (vector (metricLog P t e) unitRate) Φ) :
    SetErgodic (geoVolume (metricLog P t e) k N) (descend N Φ) :=
  accessible_ergodic d hk (geometry d g) (accessible d hk (geometry d g))

theorem physical_ergodic (d : Data P t e) (m : ModelConclusions P t e Φ I S) :
    Micro.PhysicalErgodic d m :=
  Micro.accessible_physical d m (accessible d pair_pos m.geodesic)

end Gases.Surface
