module

public import Gases.New.ConcentrationMean
public import Gases.New.RingDecay

@[expose] public section
/-! Bounds uniform in the phase of each empirical mode. Any set on which
the deterministic relaxation result starts with a fixed positive amplitude
must have exponentially small equilibrium probability. -/
noncomputable section
namespace Gases.RingGas
open Real Set MeasureTheory Filter
open scoped ENNReal

variable {n : ℕ} {κ ε : ℝ}

lemma mode_power (x : Vec n) (k θ : ℝ) :
    mode x k θ ^ 2 ≤ power x k := by
  let a := mode x k 0
  let b := mode x k (-(π/2))
  have he : mode x k θ = a*cos θ - b*sin θ := by
    have H (z : ℝ) : cos (z + -(π/2)) = sin z := by simp [cos_add]
    simp only [a,b,mode,H,add_zero,cos_add,Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    ring
  rw [he]
  change (a*cos θ-b*sin θ)^2 ≤ a^2+b^2
  linear_combination (a^2+b^2) * cos_sq_add_sin_sq θ + sq_nonneg (a*sin θ + b*cos θ)

variable [NeZero n]

theorem equilibrium_threshold (hk : Small κ) (hn : 3 ≤ n) (hε : 0 ≤ ε) :
    shellLaw κ n {p | ∃ θ, ε ≤ |observable p 1 θ| ∨ ε ≤ |observable p 2 θ|} ≤
      ENNReal.ofReal (128*exp (-(n:ℝ)*ε^2/8)) := by
  rw [neg_mul]
  refine le_trans (measure_mono ?_) (equilibrium_tail hk hn
    (by positivity : 0 ≤ (n:ℝ)*ε^2))
  rintro p ⟨θ,hθ⟩
  rw [mem_setOf_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have he (k : ℝ) (h : ε ≤ |mode (lift p.1) k θ|) : ε^2 ≤ power (lift p.1) k :=
    (pow_le_pow_left₀ hε h 2).trans (by rw [sq_abs]; exact mode_power _ _ _)
  simp only [observable,Nat.cast_one,Nat.cast_ofNat] at hθ
  exact le_max_iff.mpr (hθ.imp (he 1) (he 2))

theorem damping_probability (hk : Small κ) (hn : 3 ≤ n) (hε : 0 < ε)
    {T : ℝ} {S : Set (Gas n)} (hs : ∀ p ∈ S, PhysicalDamping hk ε T p) :
    shellLaw κ n S ≤ ENNReal.ofReal (128*exp (-(n:ℝ)*ε^2/72)) := by
  rw [show -(n:ℝ)*ε^2/72 = -(n:ℝ)*(ε/3)^2/8 by ring]
  refine le_trans (measure_mono ?_) (equilibrium_threshold hk hn (by positivity : 0 ≤ ε/3))
  intro p hp
  exact ⟨0,Or.inl ((hs p hp).1.trans (le_abs_self _))⟩

end Gases.RingGas
