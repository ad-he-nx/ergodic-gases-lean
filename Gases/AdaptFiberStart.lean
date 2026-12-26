module

public import Gases.AdaptiveBase
public import Gases.ArcRegular
public import Gases.StableCone

@[expose] public section
/-! Initial data for continuation of a local stable curve through
successive returns to a fixed exterior ball. -/
noncomputable section
namespace Gases.Adaptive
open Surface
variable [Mask]
set_option linter.unusedSectionVars false

def OpenStays (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (x v : State) (d : ℝ) : Prop :=
  ∀ s, 0 ≤ s → orbitU F Φ x d s < 0 → qtime F Φ x v d s ≤ 0

structure ArcStart (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (d : ℝ) (x : State)
    (R c C : ℝ) : Prop where
  rr : 0 < R
  rate : 0 < c
  cc : 0 < C
  data : ∃ (v : State) (γ V : ℝ → State),
    ‖v‖ = 1 ∧ contact F x v = 0 ∧ OpenStays F Φ x v d ∧
    StableArc Φ x v d R c C γ ∧ ArcRegular R C γ V ∧ V 0 = v

end Gases.Adaptive

