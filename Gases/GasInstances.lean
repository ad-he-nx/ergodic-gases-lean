module

public import Gases.General
public import Gases.SmoothTheorem
public import Gases.AdaptiveBase

@[expose] public section
/-! Common physical conclusion for the two metric constructions. -/
noncomputable section
namespace Gases
open Set Real Pole ODE Topology MeasureTheory Filter Surface Dynamics

variable {F P : ℝ → ℝ → ℝ} {e t : ℝ} {Φ : ℝ → State → State}

theorem smooth_instance (d : Data P t e) : General.Gas (metricLog P t e) := by
  have sym : General.Symmetric (metricLog P t e) :=
    ⟨log_smooth d, log_x P t e, log_y P t e, log_evenX d, log_evenY d, shift_period d 0⟩
  obtain ⟨Φ,g⟩ := General.lifted_flow sym unit_smooth
  exact General.transfer_of_complete sym (interval_properties d) (square_properties d) g
    (geodesic_ergodic d pair_pos g)

namespace Adaptive
local instance geoCirc : Fact (0 < 2*π) := ⟨by positivity⟩

theorem ergodic_of_access [Mask] (d : General.Symmetric F) (g : Geo F Φ)
    (h : Criterion F Φ Mask.m)
    (hacc : Hopf.Accessible (geoVolume F pairK 2) (descend 2 Φ) (sectionOn F 2)) :
    SetErgodic (geoVolume F pairK 2) (descend 2 Φ) := by
  haveI : IsFiniteMeasure (geoVolume F pairK 2) :=
    weighted_finite (General.density_cont d pairK 2) (density_pos _ pair_pos)
  haveI : (geoVolume F pairK 2).IsOpenPosMeasure :=
    (General.flat_ac d pair_pos).isOpenPosMeasure
  refine Hopf.hopf_ergodic (g.action 2) (g.preserves 2 _ pair_pos) (g.open_set 2) ?_ ?_ hacc
  · rw [sectionOn,zone_eq h]
    exact h.connected.isConnected.isPreconnected
  · rw [sectionOn,zone_eq h]
    exact h.visits

end Adaptive
end Gases
