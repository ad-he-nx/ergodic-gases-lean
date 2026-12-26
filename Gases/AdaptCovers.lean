module

public import Gases.AdaptiveBase
public import Gases.Covers

@[expose] public section
/-! Countable holonomy comparison domains on the marked section. -/
noncomputable section
namespace Gases.Adaptive
open MeasureTheory Surface AC
variable [Mask]

def HasCover (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (σ k : ℝ) (N : ℕ) :=
  ∃ R : ℕ → ℕ → AC.Relation, (∀ i j, ∃ C, 1 ≤ C ∧ Controlled (R i j) C) ∧
    ∀ A : ℕ → ℕ → State → Prop, (∀ i j, ∀ᵐ u ∂spaceVol, A i j u) →
      ∀ᵐ x ∂geoVolume F k N, x ∈ sectionOn F N → Covers Φ σ N R A x

end Gases.Adaptive
