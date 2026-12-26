module

public import Gases.Covers

@[expose] public section
/-! A typical base has no tracking orbit that hits a prescribed null
piece of a transversal curve, even after an arbitrary time shift. -/
noncomputable section
namespace Gases.AC
open MeasureTheory Set Real Topology Filter Surface Pole ODE Metric
open scoped ENNReal NNReal

variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ ε B k : ℝ}
  {p v w : State} {N : ℕ}

theorem avoids (g : GeometricConclusions F Φ) (cov : HasCover F Φ σ k N)
    (γ : ℝ → State) (D : Set ℝ) (hd : volume D = 0)
    (hl : ∃ K : ℝ, 0<K ∧ ∀ u ∈ D, ∀ v ∈ D, ‖γ u-γ v‖ ≤ K*|u-v|) :
    ∀ᵐ x ∂geoVolume F k N, x ∈ exterior F N → ∀ p : State, proj N p = x →
      ∀ y, Follows Φ σ p y → ∀ s ∈ D, ∀ t : ℝ, Φ t y ≠ γ s := by
  obtain ⟨R,H,full⟩ := cov
  obtain ⟨K,hk,lk⟩ := hl
  let I := ℕ × Surface.lattice N × ℚ
  let Y (m : I) (s : ℝ) := Φ (σ*m.1-(m.2.2:ℝ)) (γ s) + m.2.1.val
  let A (i j : ℕ) (u : State) := ∀ m : I, ∀ s ∈ D, ¬ R i j u (Y m s)
  have f (i j : ℕ) : ∀ᵐ u ∂spaceVol, A i j u := by
    obtain ⟨C,hc,l⟩ := H i j
    apply ae_all_iff.mpr
    intro m
    obtain ⟨L,hl,h⟩ := time_lip g (σ*m.1-(m.2.2:ℝ))
    apply curve_null (γ := Y m) hc l hd (le_max_left 1 (L*K))
    intro s hs t ht
    unfold Y
    rw [add_sub_add_right_eq_sub]
    apply (h _ _).trans
    apply (mul_le_mul_of_nonneg_left (lk s hs t ht) (zero_le_one.trans hl)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  filter_upwards [full A f] with x hx ho p hp y hy s hs t ht
  obtain ⟨i,j,n,w,r,hr,good,reach⟩ := hx ho p hp y hy
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t-r < t+r by linarith)
  have h := reach (t-q) (abs_le.mpr ⟨by linarith,by linarith⟩)
  apply good (n,w,q) s hs
  change R i j _ (Φ (σ*n-(q:ℝ)) (γ s) + w.val)
  rw [← ht,g.flow.action]
  simp only [transfer,translated g w.property,g.flow.action] at h
  rwa [show σ*n - (q:ℝ) + t = t-q + σ*n by ring]

end Gases.AC
