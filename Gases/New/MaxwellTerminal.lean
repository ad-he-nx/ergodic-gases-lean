module

public import Gases.New.MaxwellSignal

@[expose] public section
/-! Exact terminal constraints by energy compensation and zero-speed
fillers. These corrections affect only a vanishing fraction of labels. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε E : ℝ} {n : ℕ}

lemma zero_block (hn : 6 ≤ n) : Block n 0 (fun _ => 0) (fun _ _ => 0) (4*n) := by
  obtain ⟨z,hz⟩ := stationary hn
  refine ⟨z,hz,fun F t => ?_⟩
  rw [sub_zero,score]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ : Fin n, (4:ℝ))
  · apply Finset.sum_le_sum
    intro i _
    have h : (z.2 i)^2 ≤ 0 := (Finset.single_le_sum (f := fun j => z.2 j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans_eq hz.sq
    have hu : z.2 i = 0 := by nlinarith
    apply (F.bound _ _).trans; simp [hu]
  simp [mul_comm]

lemma energy_block (hr : 100000 ≤ r) (he : 0 ≤ E) (he' : E ≤ r^12) :
    Block 8 E (fun _ => 0) (fun _ _ => 0) (10*r^11) := by
  have hh : 0 < r := by linarith
  let v := √(E/8)
  have heq : v^2 = E/8 := Real.sq_sqrt (by positivity)
  have hv : |v| ≤ r^6 := by
    nlinarith [sq_abs v,show 0 ≤ r^6 by positivity]
  have H := squad (π/2) v
  simp only [cos_pi_div_two,mul_zero,zero_mul,heq,show 8*(E/8)=E by ring] at H
  apply H.weaken
  intro F t
  rw [zero_add,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
  linarith [duo_bdd F t v ((π/2:ℝ):Angle),pow_le_pow_right₀ (show 1 ≤ r by linarith)
    (by decide : 6 ≤ 11),pow_le_pow_left₀ (by norm_num) hr 11]

lemma terminalBlock (hr : 100000 ≤ r) (hε : 0 < ε) (hε' : ε ≤ 1/2) (hn : (n:ℝ)=r^12) :
    Block n n (balanced r ε) (rawGoal r ε) (500*r^11) := by
  have hh : 0 < r := by linarith
  have hu₁ : used r + 16 + 6 ≤ n := by
    have hu : (used r:ℝ)+16+6 ≤ n := by
      linarith [(used_range hr).2,pow_le_pow_left₀ (by norm_num) hr 11]
    exact_mod_cast hu
  let m := n - (used r + 16)
  have hm : 6 ≤ m := by unfold m; omega
  have hm' : (m:ℝ) ≤ 101*r^11 := by
    unfold m
    rw [Nat.cast_sub (by omega : used r+16 ≤ n),Nat.cast_add,Nat.cast_ofNat]
    linarith [(used_range hr).1]
  have he : 0 ≤ (n:ℝ)-spent r := by linarith [spent_limit hr]
  have he' : (n:ℝ)-spent r ≤ r^12 := by
    have h : 0 ≤ spent r := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    linarith
  have H := (((mainBlock hr hε hε').add (adjust_amplitude (signal_end hr hε hε'))).add
    (energy_block hr he he')).add (zero_block hm)
  rw [show used r+8+8+m=n by unfold m;omega,show spent r+0+(n-spent r)+0=(n:ℝ) by ring] at H
  simp only [add_zero,← sub_eq_add_neg] at H
  exact H.weaken (H' := rawGoal r ε) (fun _ _ => by
    rw [sub_self,abs_zero]
    linarith [pow_le_pow_left₀ (by norm_num) hr 11])

lemma terminal_level [NeZero n] {z : State n} (hz : Beam z n (balanced r ε)) (κ : ℝ) :
    free z (horizon r) ∈ shell κ n := by
  rw [shell_iff]
  refine ⟨hz.mom,?_⟩
  simp only [available,contrast,power,mode_raw,hz.one,hz.two,balanced,sub_self]
  change (∑ i, z.2 i ^ 2) = _
  rw [hz.sq]
  ring

end Gases.RingGas.Maxwell
