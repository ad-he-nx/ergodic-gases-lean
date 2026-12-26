module

public import Gases.New.MaxwellLongSignal

@[expose] public section
/-! Exact energy and momentum, and the required empirical score tolerance. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (g : Scale) {ε E : ℝ} {n : ℕ}

lemma energy_block (he : 0 ≤ E) (he' : E ≤ g.N) :
    Block 8 E (fun _ => 0) (fun _ _ => 0) (10*spare g) := by
  have hh := Np g
  let v := √(E/8)
  have heq : v^2 = E/8 := Real.sq_sqrt (by positivity)
  have hv : |v| ≤ spare g := by
    have hN : g.N ≤ spare g ^ 2 := by
      have hR := one_le_pow₀ (R1 g) (n:=5)
      have hq : g.q ≤ spare g := (le_mul_of_one_le_right (qp g).le hR).trans (reserve g)
      have he := mul_le_mul_of_nonneg_right hq (by linarith [Sp g] : 0 ≤ spare g)
      rw [show g.q*spare g = g.N by rw [spare,mul_div_cancel₀ _ (qp g).ne']] at he
      linarith
    nlinarith [sq_abs v,Sp g]
  have H := squad (π/2) v
  simp only [cos_pi_div_two,mul_zero,zero_mul,heq,show 8*(E/8)=E by ring] at H
  apply H.weaken
  intro F t
  rw [zero_add,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
  linarith [duo_bdd F t v ((π/2:ℝ):Angle),Sp g]

lemma terminalBlock (hε : 0 < ε) (hε' : ε ≤ 1/2) (hn : (n:ℝ)=g.N) :
    Block n n (balanced g ε) (rawGoal g ε) (3000*spare g) := by
  have hh := Np g
  have hu₁ : used g + 16 + 6 ≤ n := by
    have hu : (used g:ℝ)+16+6 ≤ n := by
      linarith [(used_range g).2,Sp g]
    exact_mod_cast hu
  let m := n - (used g + 16)
  have hm : 6 ≤ m := by unfold m; omega
  have hm' : (m:ℝ) ≤ 101*spare g := by
    unfold m
    rw [Nat.cast_sub (by omega : used g+16 ≤ n),Nat.cast_add,Nat.cast_ofNat]
    linarith [(used_range g).1]
  have he : 0 ≤ (n:ℝ)-spent g := by linarith [spent_limit g]
  have he' : (n:ℝ)-spent g ≤ g.N := by
    have h : 0 ≤ spent g := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    linarith
  have H := (((mainBlock g hε hε').add (adjust_amplitude (signal_end g hε hε'))).add
    (energy_block g he he')).add (zero_block hm)
  rw [show used g+8+8+m=n by unfold m;omega,show spent g+0+(n-spent g)+0=(n:ℝ) by ring] at H
  simp only [add_zero,← sub_eq_add_neg] at H
  exact H.weaken (H' := rawGoal g ε) (fun _ _ => by
    rw [sub_self,abs_zero]
    linarith [Sp g])

lemma terminal_level [NeZero n] {z : State n} (hz : Beam z n (balanced g ε)) (κ : ℝ) :
    free z (horizon g) ∈ shell κ n := by
  rw [shell_iff]
  refine ⟨hz.mom,?_⟩
  simp only [available,contrast,power,mode_raw,hz.one,hz.two,balanced,sub_self]
  change (∑ i, z.2 i ^ 2) = _
  rw [hz.sq]
  ring

end Gases.RingGas.Maxwell.Long

