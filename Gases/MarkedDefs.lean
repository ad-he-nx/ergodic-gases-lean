module

public import Gases.Temper

@[expose] public section
/-! Recurrence estimates with an exterior marker. On its strict
negative set, the marker bounds the actual Gaussian curvature above.
The differential equation always uses the actual curvature. -/
noncomputable section
namespace Gases.Marked
open Set Real
open BG (Field sqNorm)

def Below (u J D : ℝ → ℝ) :=
  ∀ s, 0 ≤ s → u s < 0 → J s * D s ≤ 0
def Above (u J D : ℝ → ℝ) :=
  ∀ s, 0 ≤ s → u s < 0 → 0 ≤ J s * D s

def Ordered (u J D : ℝ → ℝ) :=
  ∀ a b, a ≤ b → u a < 0 → u b < 0 → J a*D a ≤ J b*D b

structure Regular (k u : ℝ → ℝ) (h c : ℝ) (S : ℕ → Prop) : Prop where
  pos : 0 < h
  small : h ≤ 1
  rate : 0 < c
  start : S 0
  dense : Returns.DenseReturns S
  good : ∀ j, S j → ∀ s ∈ Icc (j : ℝ) (j+h), u s ≤ -h
  bound : ∀ s, u s < 0 → k s ≤ u s
  gains : ∀ j, S j → ∀ (J D : ℝ → ℝ), (∀ s, Field k J D s) →
    ∀ b : ℝ, (j : ℝ)+2 ≤ b → u b < 0 →
    exp (c*(b-j)) * (J j*D j) ≤ J b*D b ∧ exp (-(c*(b-j))) * (J j*D j) ≤ J b*D b

def Estimates (k u : ℝ → ℝ) (η K : ℝ) :=
  ∀ (J D L E : ℝ → ℝ), (∀ s, Field k J D s) → (∀ s, Field k L E s) →
    Below u J D → Above u L E → Ordered u J D → Ordered u L E →
      (∀ n m : ℕ, m ≤ n → sqNorm J D n ≤ K * exp (2*(η*m - 3*η*((n:ℝ)-m))) *
        sqNorm (J+L) (D+E) m) ∧
      (∀ n m : ℕ, n ≤ m → sqNorm L E n ≤ K * exp (2*(η*m)) * sqNorm (J+L) (D+E) m)

end Gases.Marked
