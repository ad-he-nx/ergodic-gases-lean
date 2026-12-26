module

public import Gases.New.RingSlices
public import Gases.New.RingPermutation

@[expose] public section
/-! Control of permutation unions on the shell and on each total-angle fiber.
Shrinking the radius by N⁴ offsets the number of relabelings. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}

def permBox (x : State n) (r : ℝ) :=
  ⋃ σ : Equiv.Perm (Fin n), orbitBox (x.1 ∘ σ,x.2 ∘ σ) r

theorem perm_upper [NeZero n] {a T : ℝ} (hn : 4096 ≤ n) (hk : Small κ)
    (x : State n) (ha : 0 < a) (ha' : 2*a ≤ 1) (hu : a ≤ exp (-2*T)) (hT : 3 ≤ T)
    (μ : Measure (Gas n)) (hμ : μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ)) :
    μ (permBox x (a/n/n/n/n)) ≤ ENNReal.ofReal (exp (-(n:ℝ)*T/2)) := by
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n:ℝ) := by linarith
  let S := T+2*log n
  let b := a/n/n/n/n
  have hs : 3 ≤ S := by unfold S; linarith [Real.log_nonneg hn₁]
  have hb : 0 < b := by unfold b; positivity
  have hb' : 2*b ≤ 1 := by
    have H (y : ℝ) (hy : 0 ≤ y) : y/n ≤ y := div_le_self hy hn₁
    have h : b ≤ a := (H _ (by positivity)).trans
      ((H _ (by positivity)).trans ((H _ (by positivity)).trans (H _ ha.le)))
    linarith
  have he : b ≤ exp (-2*S) := by
    rw [show -2*S = -2*T - log n - log n - log n - log n by unfold S; ring]
    simp only [Real.exp_sub,Real.exp_log hn₀]
    unfold b
    gcongr
  have h (σ : Equiv.Perm (Fin n)) :
      μ (orbitBox (x.1 ∘ σ,x.2 ∘ σ) b) ≤ ENNReal.ofReal (exp (-(n:ℝ)*S/2)) := by
    have H := orbit_upper hk (show 6 ≤ n by omega) (x.1 ∘ σ,x.2 ∘ σ) hb hb' he hs
    rcases hμ with rfl|⟨γ,rfl⟩
    · exact H
    · rw [conditioned_orbit]
      exact H
  unfold permBox
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum h).trans
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hf : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  apply (mul_le_mul_of_nonneg_right hf (exp_pos _).le).trans
  have hp : (n:ℝ)^n = exp (n*log (n:ℝ)) := by rw [Real.exp_nat_mul,Real.exp_log hn₀]
  rw [hp,←Real.exp_add]
  exact le_of_eq (by unfold S; congr 1; ring)

end Gases.RingGas
