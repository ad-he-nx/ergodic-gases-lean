module

public import Gases.TorusCone

@[expose] public section
/-! Nullity of the three coordinate projections of a set of lifted states. -/
noncomputable section
namespace Gases.Surface
open Set MeasureTheory

def DropsNull (A : Set State) :=
  volume (Prod.fst '' A) = 0 ∧
  volume ((fun z : State => (z.1.1,z.2)) '' A) = 0 ∧
  volume ((fun z : State => (z.1.2,z.2)) '' A) = 0

end Gases.Surface
