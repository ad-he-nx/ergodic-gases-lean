module

public import Gases.New.RingShell

@[expose] public section
/-! Liouville volume restricted to zero total momentum. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}

def place (p : Positions n × Hyper n) : Gas n := (p.1,fun i => p.2.val i)

def ambient (n : ℕ) : Measure (Gas n) := ((uniform n).prod volume).map place

lemma place_cont : Continuous (place (n := n)) :=
  continuous_fst.prodMk (continuous_pi fun i => (hyper_coord i).comp continuous_snd)

lemma place_meas : Measurable (place (n := n)) :=
  measurable_fst.prodMk (Measurable.of_eval fun i => (hyper_coord i).measurable.comp measurable_snd)

end Gases.RingGas
