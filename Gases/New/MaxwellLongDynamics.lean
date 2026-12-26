module

public import Gases.New.MaxwellLongRiemann
public import Gases.New.MaxwellLongTerminal

@[expose] public section
/-! Free comparison and backward propagation on every admissible scale. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (g : Scale) {ε κ : ℝ} {n : ℕ}

lemma freeControl (hM : moment₁₀ ≤ g.R) (hε : 0 < ε) (hε' : ε ≤ 1/2) (hn : (n:ℝ)=g.N)
    {z : State n} (hz : ∀ F t, |score z F t - rawGoal g ε F t| ≤ 3000*spare g)
    {t : ℝ} (ht : t ∈ Icc 0 (horizon g)) :
    Control (cover (free z t)) (3700/g.q+136/(1+t)) := by
  intro F
  have hh := Np g
  have hq := qp g
  have hs : 0 < spare g := by linarith [Sp g]
  have ht' := ht.1
  have H := response_lattice g F t hM ht (tilt_le hε hε')
  have hj : |rawGoal g ε F t - budget g*target F| ≤ g.N*(100/g.q+136/(1+t)) := by
    rw [rawGoal,← mul_sub,abs_mul,abs_of_nonneg (budget_pos g)]
    exact mul_le_mul (budget_le g) H (abs_nonneg _) (by positivity)
  have he : |budget g*target F-g.N*target F| ≤ 600*spare g := by
    rw [budget,sub_mul,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 100*spare g)]
    apply (mul_le_mul_of_nonneg_left (target_bound F) (by positivity : 0 ≤ 100*spare g)).trans_eq
    ring
  change |(n:ℝ)⁻¹*score z F t - target F| ≤ _
  rw [hn,inv_mul_eq_div,div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < g.N),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 3000*spare g + (g.N*(100/g.q+136/(1+t)) + 600*spare g) :=
      (abs_sub_le _ (rawGoal g ε F t) _).trans
        (add_le_add (hz _ _) ((abs_sub_le _ (budget g*target F) _).trans (add_le_add hj he)))
    _ = _ := by unfold spare; field_simp; ring


variable [NeZero n]

lemma start (hM : moment₁₀ ≤ g.R) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (hn : (n:ℝ)=g.N) :
    ∃ x ∈ shell κ n, ε/3 + ε/10 ≤ observable (cover x) 1 0 ∧
      (∀ t ∈ Icc 0 (horizon g), ∀ θ,
        |observable (physical hk t (cover x)) 1 θ| +
        |observable (physical hk t (cover x)) 2 θ| ≤ 5*exp (-t)) ∧
      ∀ t ∈ Icc 0 (horizon g),
        Control (physical hk t (cover x)) (3700/g.q+137/(1+t)) := by
  obtain ⟨z,hz,he⟩ := terminalBlock g hε hε' hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have ht₀ : 0 ≤ horizon g := by linarith [large g]
  have hs : ∀ s ∈ Icc 0 (horizon g), ∀ θ, |mode (free z s).1 1 θ| ≤ 3*ε*exp (-s) := by
    intro s h θ
    rw [mode_raw,hz.one,abs_mul,abs_of_pos (inv_pos.mpr hn'),abs_mul]
    apply (inv_mul_le_iff₀ hn').mpr
    rw [hn]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (corrected_decay g hε h)
  let x := startFrom hk z (horizon g)
  have hc := free_mode_criterion hk ht₀ (by positivity : 0 ≤ 3*ε)
    hs (fun s _ θ => second_profile hz s θ)
  have hx : ‖x-z‖ ≤ 2*κ*(3*ε) := by
    simpa [x] using! hc.1 0 ⟨le_rfl,ht₀⟩
  have hz0 : 99/200*ε ≤ mode z.1 1 0 := by
    have hu := corrected_large g hε
    rw [← hn] at hu
    have he : mode (free z 0).1 1 0 = (n:ℝ)⁻¹ * balanced g ε 0 := by
      rw [mode_raw,hz.one,cos_zero,mul_one]
    have hn0 := (le_inv_mul_iff₀ hn').mpr hu
    rw [← he] at hn0
    simpa using! hn0
  have hx' : |mode x.1 1 0 - mode z.1 1 0| ≤ 2*κ*(3*ε) :=
    by simpa using! (mode_error (p := x) (q := z) 1 0).trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  refine ⟨x,terminal_in_shell hk (terminal_level g hz κ),?_,?_,?_⟩
  · rw [observable_cover,Nat.cast_one]
    nlinarith [(abs_le.mp hx').1,mul_le_mul_of_nonneg_right hk.2 hε.le]
  · intro t ht θ
    rw [physical_cover,observable_cover,observable_cover,Nat.cast_one,Nat.cast_ofNat]
    have hq : ‖x-x‖ ≤ exp (-2*horizon g) := by simpa using! (exp_pos (-2*horizon g)).le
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
  exact ((freeControl g hM hε hε' hn he ht).near hw).mono (by apply le_of_eq; ring)

end Gases.RingGas.Maxwell.Long

