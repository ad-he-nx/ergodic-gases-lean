module

public import Gases.TransportNull
public import Gases.Follow

@[expose] public section
/-! The countably many local Lipschitz estimates cover every
exponentially tracking pair based at a typical exterior point. -/
noncomputable section
namespace Gases.AC
open MeasureTheory Set Real Topology Filter Surface Pole ODE Metric
open Returns (width width_pos)
open scoped ENNReal NNReal

variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ ε B k : ℝ}
  {p v w : State} {N : ℕ}

abbrev Relation := State → State → Prop

def Covers (Φ : ℝ → State → State) (σ : ℝ) (N : ℕ)
    (R : ℕ → ℕ → Relation) (A : ℕ → ℕ → State → Prop) (x : Bundle N) :=
  ∀ p : State, proj N p = x → ∀ y, Follows Φ σ p y →
    ∃ (i j n : ℕ) (w : Surface.lattice N) (r : ℝ), 0 < r ∧
      A i j (transfer Φ σ n w p) ∧
      ∀ θ : ℝ, |θ| ≤ r → R i j (transfer Φ σ n w p) (Φ θ (transfer Φ σ n w y))

def HasCover (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (σ k : ℝ) (N : ℕ) :=
    ∃ R : ℕ → ℕ → Relation, (∀ i j, ∃ C, 1 ≤ C ∧ Controlled (R i j) C) ∧
      ∀ A : ℕ → ℕ → State → Prop, (∀ i j, ∀ᵐ u ∂spaceVol, A i j u) →
        ∀ᵐ x ∂geoVolume F k N, x ∈ exterior F N →
          Covers Φ σ N R A x

end Gases.AC
