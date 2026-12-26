module

public import Gases.New.RingVolume
public import Gases.New.RingWindow

@[expose] public section
/-! Quantitative probability of the explicit open sets. Both estimates refer
to the sets constructed here and concern the two forced modes. -/
noncomputable section
namespace Gases.RingGas
open Real Set Metric MeasureTheory
open scoped ENNReal
variable {n r : ℕ} {κ ε : ℝ}

lemma log_scale (hr : 1 ≤ r) (hn : (n:ℝ) ≤ 131072*(r:ℝ)^5) (hn' : 0 < (n:ℝ)) :
    log n ≤ 8*duration r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := by linarith
  have h := Real.log_le_log hn' hn
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    show (131072:ℝ) = 2^17 by norm_num,Real.log_pow] at h
  norm_num at h
  have hl := (duration_bounds hr).1
  nlinarith [Real.log_le_sub_one_of_pos hr₀,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma radius_bounds (hr : 1 ≤ r) (hn : (n:ℝ) ≤ 131072*(r:ℝ)^5) (hn' : 0 < (n:ℝ))
    (hε : 0 < ε) :
    let a := min (ε/10) (exp (-2*duration r))
    exp (-(40+2*|log ε|)*n*duration r) ≤ (a/(256*n))^(2*n) ∧
    (2*a)^n ≤ exp (-(n:ℝ)*duration r) := by
  intro a
  let T := duration r
  have hT : 3 ≤ T := by
    have h : (1:ℝ) ≤ (r:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hr)
    exact le_trans (by linarith) (duration_bounds hr).1
  have ha : 0 < a := by unfold a; positivity
  have hN : log n ≤ 8*T := log_scale hr hn hn'
  have hl : -(|log ε|+9+2*T) ≤ log a := by
    have h₁ : -(|log ε|+9+2*T) ≤ log (ε/10) := by
      rw [log_div hε.ne' (by norm_num)]
      linarith [neg_le_abs (log ε),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    have h₂ : -(|log ε|+9+2*T) ≤ log (exp (-2*T)) := by
      rw [Real.log_exp]
      linarith [abs_nonneg (log ε)]
    unfold a
    rcases le_total (ε/10) (exp (-2*duration r)) with he|he
    · rw [min_eq_left he]; exact h₁
    · rw [min_eq_right he]; exact h₂
  constructor
  · have h : -(20+|log ε|)*T ≤ log (a/(256*n)) := by
      rw [Real.log_div ha.ne' (by positivity),Real.log_mul (by norm_num) hn'.ne',
        show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
      norm_num
      nlinarith [abs_nonneg (log ε),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    apply (Real.le_log_iff_exp_le (by positivity)).mp
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact le_trans (by unfold T; apply le_of_eq; ring)
      (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(n:ℝ) by positivity))
  · have h : 2*a ≤ exp (-T) := by
      have h₁ : 2 ≤ exp T := by linarith [Real.add_one_le_exp T]
      apply (mul_le_mul h₁ (min_le_right _ _) ha.le (exp_pos T).le).trans
      rw [← Real.exp_add,Real.exp_le_exp]
      unfold T
      linarith
    have hu := pow_le_pow_left₀ (by positivity) h n
    rw [←Real.exp_nat_mul] at hu
    exact hu.trans_eq (by unfold T; congr 1; ring)


variable [NeZero n]

/-- Every sufficiently large system admits a relatively open preparation of
probability between exp(-C(ε)NT) and exp(-NT). Its damping window has length
comparable to N^(2/5). This conclusion concerns the first two spatial modes. -/
theorem quantified_damping (hn : 4096 ≤ n) (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ (T : ℝ) (U : Set (Gas n)), 0 < T ∧ T^5 ≤ (n:ℝ)^2 ∧
      (n:ℝ)^2 ≤ (131072:ℝ)^2*T^5 ∧ IsOpen U ∧
      ENNReal.ofReal (exp (-(40+2*|log ε|)*n*T)) ≤ shellLaw κ n (U ∩ level κ n) ∧
      shellLaw κ n (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-(n:ℝ)*T)) ∧
      ∀ p ∈ U ∩ level κ n, PhysicalDamping hk ε T p := by
  obtain ⟨r,hr,hN,hu⟩ := choose_order hn
  obtain ⟨x,hx,hb⟩ := long_ball hr hN hk hε hε'
  let a := min (ε/10) (exp (-2*duration r))
  let U := cover '' ball x a
  have hU : IsOpen U := cover_open _ isOpen_ball
  have heq : (U ∩ level κ n : Set (Gas n)) =ᵐ[shellLaw κ n] U := by
    filter_upwards [shell_support hk (show 2 ≤ n by omega)] with p h
    exact and_iff_left h
  have hl := (duration_bounds hr).1
  have h₀ : 4096*(r:ℝ)^5 ≤ n := by exact_mod_cast hN
  have h₁ : (n:ℝ) < 4096*((r:ℝ)+1)^5 := by exact_mod_cast hu
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hR : (n:ℝ) ≤ 131072*(r:ℝ)^5 := by
    have h : ((r:ℝ)+1)^5 ≤ (2*(r:ℝ))^5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith
  obtain ⟨hlo,hup⟩ := radius_bounds hr hR (Nat.cast_pos.mpr (NeZero.pos n)) hε
  have hn' : 3 ≤ n := by omega
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (min_le_left _ _).trans (by linarith)
  refine ⟨duration r,U,duration_pos r,?_,?_,hU,?_,?_,?_⟩
  · have h := (duration_bounds hr).2
    linarith [pow_le_pow_left₀ (by positivity) h₀ 2,pow_le_pow_left₀ (duration_pos r).le h 5,
      show 0 ≤ (r:ℝ)^10 by positivity]
  · have h : (r:ℝ)^2 ≤ duration r := by nlinarith
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2,pow_le_pow_left₀ (sq_nonneg _) h 5]
  · rw [measure_congr heq]
    exact (ENNReal.ofReal_le_ofReal hlo).trans (shell_lower hn' hk hx ha ha')
  · rw [measure_congr heq]
    exact (shell_upper hn' hk x ha ha').trans (ENNReal.ofReal_le_ofReal hup)
  · rintro _ ⟨⟨q,hq,rfl⟩,_⟩
    simpa only [PhysicalDamping,physical_cover,observable_cover,Nat.cast_one,Nat.cast_ofNat,Damped]
      using hb q hq

end Gases.RingGas
