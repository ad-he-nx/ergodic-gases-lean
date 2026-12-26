module

public import Gases.New.ScatterProfile

@[expose] public section
/-! The half-line with negative input times frozen at zero. -/
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff

abbrev Line := Space Unit
def τ (z : ℝ × Unit) := max 0 z.1

lemma τ_nonneg (z : ℝ × Unit) : 0 ≤ τ z := le_max_left _ _

@[fun_prop] lemma τ_cont : Continuous τ := continuous_const.max continuous_fst

end Gases.RingGas.Scattering
