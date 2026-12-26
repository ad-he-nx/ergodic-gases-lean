module

public import Gases.ConePair

@[expose] public section
/-! The quantitative estimates in state coordinates. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ η : ℝ} {p v w : State}

def VEstimates (Φ : ℝ → State → State) (p v w : State) (σ η B : ℝ) :=
  ∀ a b : ℝ,
    (∀ n m : ℕ, m ≤ n →
      ‖liftT Φ p (a • v) (σ*n)‖ ≤ B * exp (η*m - 3*η*((n:ℝ)-m)) *
        ‖liftT Φ p (a • v + b • w) (σ*m)‖) ∧
    (∀ n m : ℕ, n ≤ m →
      ‖liftT Φ p (b • w) (σ*n)‖ ≤ B * exp (η*m) * ‖liftT Φ p (a • v + b • w) (σ*m)‖)

lemma frames_estimate {A K z r s : ℝ} {u w : State} (ha : 0 < A) (hk : 0 < K)
    (hu : ‖u‖^2 ≤ A * r) (hw : s ≤ A * ‖w‖^2)
    (h : r ≤ K * exp (2*z) * s) : ‖u‖ ≤ (A * √K) * exp z * ‖w‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have he := hu.trans (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left hw (by positivity))) ha.le)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hk.le,← exp_nat_mul]
  push_cast
  linarith

def Comparison (F : ℝ → ℝ → ℝ) (A : ℝ) :=
  ∀ x v : State, contact F x v = 0 →
    ‖v‖^2 ≤ A * ((J F x v)^2 + (R F x v)^2) ∧
    (J F x v)^2 + (R F x v)^2 ≤ A * ‖v‖^2

lemma comparison_along (g : GeometricConclusions F Φ) (dir : σ^2 = 1)
    {A : ℝ} (f : Comparison F A) (cv : contact F p v = 0) (s : ℝ) :
    let E := BG.sqNorm (transJ F Φ p v σ) (transD F Φ p v σ) s
    ‖liftT Φ p v (σ*s)‖^2 ≤ A*E ∧ E ≤ A*‖liftT Φ p v (σ*s)‖^2 := by
  simp only [BG.sqNorm,transD,transJ,mul_pow,dir,one_mul]
  exact f _ _ ((g.invariant p v _).trans cv)

lemma vector_estimate (g : GeometricConclusions F Φ) (dir : σ^2 = 1)
    (pair : Opposite F Φ p v w σ)
    (ord : ∀ J D : ℝ → ℝ, (∀ s, BG.Field (orbitK F Φ p σ) J D s) →
      BG.Ordered (orbitK F Φ p σ) J D)
    {A K : ℝ} (ha : 0 < A) (f : Comparison F A)
    (hk : 0 < K) (est : BG.Estimates (orbitK F Φ p σ) η K) :
    VEstimates Φ p v w σ η (A * √K) := by
  intro a b
  have eq := actual_field g.smooth g.flow p (a • v) dir
  have eq' := actual_field g.smooth g.flow p (b • w) dir
  have neg : BG.Below (orbitK F Φ p σ) (transJ F Φ p (a • v) σ) (transD F Φ p (a • v) σ) := by
    intro s hs hi
    change qtime F Φ p (a • v) σ s ≤ 0
    rw [qtime_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (pair.stable s hs hi)
  have pos : BG.Above (orbitK F Φ p σ) (transJ F Φ p (b • w) σ) (transD F Φ p (b • w) σ) := by
    intro s hs hi
    change 0 ≤ qtime F Φ p (b • w) σ s
    rw [qtime_scale]
    exact mul_nonneg (sq_nonneg _) (pair.other s hs hi)
  have both := est _ _ _ _ eq eq' neg pos (ord _ _ eq) (ord _ _ eq')
  rw [(trans_sum _ _ _ _ _ _).1,(trans_sum _ _ _ _ _ _).2] at both
  have cv := contact_scale_zero a pair.cv
  have cw := contact_scale_zero b pair.cw
  constructor
  · intro n m h
    exact frames_estimate ha hk (comparison_along g dir f cv n).1 (comparison_along g dir f (contact_add_zero cv cw) m).2 (both.1 n m h)
  · intro n m h
    exact frames_estimate ha hk (comparison_along g dir f cw n).1 (comparison_along g dir f (contact_add_zero cv cw) m).2 (both.2 n m h)

end Gases.Surface
