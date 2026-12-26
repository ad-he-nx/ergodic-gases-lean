module

public import Gases.Models

public import Gases.New.MaxwellDynamics

@[expose] public section
/-! The two-sided probability estimate on the physical shell and every
conditioned angle, for a single relatively open permutation-invariant set.
The time window and the empirical rate are the stated fractional powers. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε κ : ℝ} {n : ℕ}

lemma longRadius (hε : 0 < ε) (hr : 100000 ≤ r) (hn : (n:ℝ)=r^12) :
    exp (-(40+2*|log ε|)*n*horizon r) ≤
      (min (ε/10) (exp (-2*horizon r))/(256*n))^(2*n) := by
  let T := horizon r
  let a := min (ε/10) (exp (-2*T))
  have hr' : 0 < r := by linarith
  have hn' : 0 < (n:ℝ) := hn.symm ▸ (by positivity : 0 < r^12)
  have hT : 3 ≤ T := by unfold T; linarith [large (above hr)]
  have ha : 0 < a := by unfold a; positivity
  have hN : log n ≤ 8*T := by
    rw [hn,Real.log_pow]
    unfold T horizon
    push_cast
    linarith [Real.log_le_sub_one_of_pos hr',
      mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ r^3),
      pow_le_pow_right₀ (show 1 ≤ r by linarith) (by decide : 1 ≤ 3)]
  have hl : -(|log ε|+9+2*T) ≤ log a := by
    have h₁ : -(|log ε|+9+2*T) ≤ log (ε/10) := by
      rw [log_div hε.ne' (by norm_num)]
      linarith [neg_le_abs (log ε),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    have h₂ : -(|log ε|+9+2*T) ≤ log (exp (-2*T)) := by
      rw [Real.log_exp]
      linarith [abs_nonneg (log ε)]
    unfold a
    rcases le_total (ε/10) (exp (-2*T)) with he|he
    · rw [min_eq_left he]; exact h₁
    · rw [min_eq_right he]; exact h₂
  have h : -(20+|log ε|)*T ≤ log (a/(256*n)) := by
    rw [Real.log_div ha.ne' (by positivity),Real.log_mul (by norm_num) hn'.ne',
      show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
    norm_num
    nlinarith [abs_nonneg (log ε),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact le_trans (by unfold T; apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(n:ℝ) by positivity))

def Selection (κ ε : ℝ) (U : Set (Gas n)) : Prop :=
  IsOpen U ∧
  (∀ σ : Equiv.Perm (Fin n), ∀ p : Gas n, relabel σ p ∈ U ↔ p ∈ U) ∧
  ∀ μ : Measure (Gas n), μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ) →
    ENNReal.ofReal (exp (-(200+10*|log ε|)*n*window n)) ≤ μ (U ∩ level κ n) ∧
    μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-(n:ℝ)*window n/2))

lemma root12 (n : ℕ) :
    (n:ℝ) = ((n:ℝ)^(1/12:ℝ))^12 := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma window_eq (n : ℕ) : window n = horizon ((n:ℝ)^(1/12:ℝ)) := by
  rw [window,horizon,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma rate_bound (hr : 100000 ≤ r) (hn : (n:ℝ)=r^12)
    (hr' : r = (n:ℝ)^(1/12:ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    exp (-t) + π/n + (1200/r+137/(1+t)) ≤ rate n t := by
  have hh : 0 < r := by linarith
  have h : π/n ≤ 4/r := by
    rw [hn]
    exact div_le_div₀ (by norm_num) Real.pi_lt_four.le hh
      (by simpa using! pow_le_pow_right₀ (show 1 ≤ r by linarith) (by decide : 1 ≤ 12))
  rw [rate,Real.rpow_neg (Nat.cast_nonneg _),← hr']
  apply le_trans (add_le_add (add_le_add (exp_inv ht) h) le_rfl)
  field_simp
  nlinarith

theorem dual_window (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ U : Set (Gas n), Selection κ ε U ∧
    ∀ p ∈ U, ε/3 < (Z p 1).re ∧ ∀ t ∈ Icc 0 (window n),
      ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ 16*exp (-t) ∧
      Control (physical hk t p) (rate n t) := by
  have h₁ : Tendsto (fun n : ℕ => (n:ℝ)^(1/12:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => ε*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [eventually_ge_atTop 4096,h₁.eventually (eventually_ge_atTop 100000),
    h₂.eventually (eventually_gt_atTop 600)] with n hn hr hbig
  intro hn₀
  let r := (n:ℝ)^(1/12:ℝ)
  let a := min (ε/10) (exp (-2*horizon r))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ ε/10 := min_le_left _ _
  have hu : a ≤ exp (-2*horizon r) := min_le_right _ _
  obtain ⟨x,hx,hs,hd,hf⟩ := start hr hk hε hε' (root12 n)
  refine ⟨orbitPatch x (a/n/n/n/n),⟨orbitPatch_open _ _,
    fun σ p => orbitPatch_permutation σ p _ _,?_⟩,?_⟩
  · rw [window_eq]
    exact patch_size hn hk hx ha (by linarith) hu (by linarith [large (above hr)])
      (longRadius hε hr (root12 n))
  intro p hp
  have H := patch_dynamics hn hk ha ha' hu hbig hs hd hp
  refine ⟨H.1,?_⟩
  rw [window_eq]
  intro t ht
  exact ⟨(H.2 t ht).2,((hf t ht).near (H.2 t ht).1).mono (rate_bound hr (root12 n) rfl ht.1)⟩

end Gases.RingGas.Maxwell
