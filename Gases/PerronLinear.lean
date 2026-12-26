module

public import Gases.Lift
public import Gases.PerronBounds

@[expose] public section
/-! Linear input to the local stable curve construction. -/
noncomputable section
namespace Gases.Surface
open ODE Real

def unitDerivative (Φ : ℝ → State → State) (p : State) (σ : ℝ) (n : ℕ) :=
  fderiv ℝ (Φ σ) (Φ (σ*n) p)

structure LinearRates (Φ : ℝ → State → State) (p v : State) (σ η K : ℝ)
    (P Q : ℕ → ℕ → State →L[ℝ] State) : Prop where
  eta : 0 < η
  k : 0 < K
  fixed : P 0 0 v = v
  split : ∀ n w, P n n w + Q n n w = w
  forward : ∀ n m w, unitDerivative Φ p σ n (P n m w) = P (n+1) m w
  backward : ∀ n m w, unitDerivative Φ p σ n (Q n m w) = Q (n+1) m w
  stable : ∀ n m : ℕ, m ≤ n → ∀ w, ‖P n m w‖ ≤ K * exp (η*m - 3*η*((n:ℝ)-m)) * ‖w‖
  other : ∀ n m : ℕ, n ≤ m → ∀ w, ‖Q n m w‖ ≤ K * exp (η*m) * ‖w‖

def LinearInput (Φ : ℝ → State → State) (p v : State) (σ : ℝ) :=
  ∃ (η K : ℝ) (P Q : ℕ → ℕ → State →L[ℝ] State), LinearRates Φ p v σ η K P Q

end Gases.Surface
