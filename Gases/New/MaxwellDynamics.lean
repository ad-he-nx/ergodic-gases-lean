module

public import Gases.New.MaxwellFree

@[expose] public section
/-! The actual nonlinear dynamics inherit the whole-distribution estimate
by the terminal comparison and the uniform stability of the orbit patch. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε κ : ℝ} {n : ℕ} [NeZero n]

lemma exp_inv {t : ℝ} (ht : 0 ≤ t) : exp (-t) ≤ 1/(1+t) := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp t])

lemma start (hr : 100000 ≤ r) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (hn : (n:ℝ)=r^12) :
    ∃ x ∈ shell κ n, ε/3 + ε/10 ≤ observable (cover x) 1 0 ∧
      (∀ t ∈ Icc 0 (horizon r), ∀ θ,
        |observable (physical hk t (cover x)) 1 θ| +
        |observable (physical hk t (cover x)) 2 θ| ≤ 5*exp (-t)) ∧
      ∀ t ∈ Icc 0 (horizon r),
        Control (physical hk t (cover x)) (1200/r+137/(1+t)) := by
  obtain ⟨z,hz,he⟩ := terminalBlock hr hε hε' hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have ht₀ : 0 ≤ horizon r := by linarith [large (above hr)]
  have hs : ∀ s ∈ Icc 0 (horizon r), ∀ θ, |mode (free z s).1 1 θ| ≤ 3*ε*exp (-s) := by
    intro s h θ
    rw [mode_raw,hz.one,abs_mul,abs_of_pos (inv_pos.mpr hn'),abs_mul]
    apply (inv_mul_le_iff₀ hn').mpr
    rw [hn]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (corrected_decay hr hε h)
  let x := startFrom hk z (horizon r)
  have hc := free_mode_criterion hk ht₀ (by positivity : 0 ≤ 3*ε)
    hs (fun s _ θ => second_profile hz s θ)
  have hx : ‖x-z‖ ≤ 2*κ*(3*ε) := by
    simpa [x] using! hc.1 0 ⟨le_rfl,ht₀⟩
  have hz0 : 99/200*ε ≤ mode z.1 1 0 := by
    have hu := corrected_large hr hε
    rw [← hn] at hu
    have he : mode (free z 0).1 1 0 = (n:ℝ)⁻¹ * balanced r ε 0 := by
      rw [mode_raw,hz.one,cos_zero,mul_one]
    have hn0 := (le_inv_mul_iff₀ hn').mpr hu
    rw [← he] at hn0
    simpa using! hn0
  have hx' : |mode x.1 1 0 - mode z.1 1 0| ≤ 2*κ*(3*ε) :=
    by simpa using! (mode_error (p := x) (q := z) 1 0).trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  refine ⟨x,terminal_in_shell hk (terminal_level hz κ),?_,?_,?_⟩
  · rw [observable_cover,Nat.cast_one]
    nlinarith [(abs_le.mp hx').1,mul_le_mul_of_nonneg_right hk.2 hε.le]
  · intro t ht θ
    rw [physical_cover,observable_cover,observable_cover,Nat.cast_one,Nat.cast_ofNat]
    have hq : ‖x-x‖ ≤ exp (-2*horizon r) := by simpa using! (exp_pos (-2*horizon r)).le
    exact ((hc.2 x hq t ht).2 θ).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hk.2 hε.le])
        (exp_pos _).le)
  intro t ht
  rw [physical_cover]
  have hw : W₁ (cover (flow hk t x)) (cover (free z t)) ≤ 1/(1+t) := by
    apply (same_bound _ _).trans
    apply le_trans (b := exp (-t)) _ (exp_inv ht.1)
    have hl := hc.1 t ht
    change ‖flow hk t x - free z t‖ ≤ _ at hl
    have ha : 2*κ*(3*ε) ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right hk.2 hε.le]
    linarith [mul_le_mul_of_nonneg_right ha (exp_pos (-t)).le]
  exact ((freeControl hr hε hε' hn he ht).near hw).mono (by apply le_of_eq; ring)

end Gases.RingGas.Maxwell
