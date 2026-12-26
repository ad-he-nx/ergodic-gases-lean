module

public import Gases.New.MaxwellDyadicFreeBound
public import Gases.New.MaxwellDyadicHalf

@[expose] public section
/-! A necessary linear upper bound on the duration of exponential
damping for any interacting trajectory with a fixed initial mode.
No restrictions on energy, momentum, or particle labels enter. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Turan
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology

variable {n : ℕ} [NeZero n] {κ B T A : ℝ} {γ : ℝ → State n}

def Damping (γ : ℝ → State n) (A T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ k : ℝ, k = 1 ∨ k = 2 →
    ∀ θ, |mode (γ t).1 k θ| ≤ A * exp (-t)

lemma improve (hk : Small κ) (hg : Motion κ γ)
    (hA : 0 ≤ A) (ha : Damping γ A T) (hB : 0 ≤ B) (h : HalfBound γ B T) :
    HalfBound γ (max (3/4*B) (A*exp (-(T-20*n)/2))) T := by
  intro t ht k hk' θ
  rcases le_total (t+20*n) T with hT|hT
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    have h₁ := modal_error hk hg hB h ht hk' θ
    have h₂ := free_shrink (terminal γ T) k (show 0 ≤ 5/4*B by positivity) ht.1 hT
      (fun u hu => free_half hk hg hB h u hu k hk') θ
    have h₃ := abs_sub_abs_le_abs_sub (mode (γ t).1 k θ)
      (mode (free (terminal γ T) t).1 k θ)
    linarith [show 0 ≤ B*exp (-t/2) by positivity]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  apply (ha t ht k hk' θ).trans
  rw [mul_assoc,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hA

lemma envelope (hk : Small κ) (hg : Motion κ γ)
    (hA : 0 ≤ A) (ha : Damping γ A T) :
    HalfBound γ (A*exp (-(T-20*n)/2)) T := by
  let C := A*exp (-(T-20*n)/2)
  have hc : 0 ≤ C := by unfold C; positivity
  have H (j : ℕ) : HalfBound γ (C + (3/4)^j * A) T := by
    induction j with
    | zero =>
      intro t ht k hk' θ
      apply (ha t ht k hk' θ).trans
      exact mul_le_mul (by simp;exact hc) (exp_le_exp.mpr (by linarith [ht.1]))
        (exp_pos _).le (by positivity)
    | succ j ih =>
      have he := improve hk hg hA ha (by positivity) ih
      intro t ht k hk' θ
      apply (he t ht k hk' θ).trans
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply max_le
      · rw [pow_succ]
        linarith
      exact le_add_of_nonneg_right (by positivity)
  have hh : Tendsto (fun j : ℕ => C + (3/4)^j*A) atTop (𝓝 C) := by
    have hx := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
    simpa only [zero_mul,add_zero] using! (hx.mul_const A).const_add C
  intro t ht k hk' θ
  exact ge_of_tendsto (hh.mul_const (exp (-t/2)))
    (Eventually.of_forall fun j => H j t ht k hk' θ)

omit [NeZero n] in
lemma observable_le (p : Gas n) (k : ℕ) (θ : ℝ) :
    |observable p k θ| ≤ ‖Z p k‖ := by
  rw [observable_re]
  apply (Complex.abs_re_le_norm _).trans_eq
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

lemma lift_damping (hk : Small κ) {p : State n}
    (h : ∀ t ∈ Icc 0 T,
      ‖Z (physical hk t (cover p)) 1‖ + ‖Z (physical hk t (cover p)) 2‖ ≤ A*exp (-t)) :
    Damping (fun t => flow hk t p) A T := by
  intro t ht k hk' θ
  have hs := h t ht
  rw [physical_cover] at hs
  have h₁ := observable_le (cover (flow hk t p)) 1 θ
  have h₂ := observable_le (cover (flow hk t p)) 2 θ
  rw [observable_cover,Nat.cast_one] at h₁
  rw [observable_cover,Nat.cast_ofNat] at h₂
  rcases hk' with rfl|rfl <;> linarith [abs_nonneg (mode (flow hk t p).1 1 θ),
    abs_nonneg (mode (flow hk t p).1 2 θ)]

theorem initial_bound (hk : Small κ) {p : Gas n} (hT : 0 ≤ T) (hA : 0 ≤ A)
    (h : ∀ t ∈ Icc 0 T,
      ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ A*exp (-t)) :
    ‖Z p 1‖ ≤ A*exp (-(T-20*n)/2) ∧ ‖Z p 2‖ ≤ A*exp (-(T-20*n)/2) := by
  obtain ⟨x,rfl⟩ := cover_onto p
  have he := envelope hk (trajectory hk x) hA (lift_damping hk h) 0 ⟨le_rfl,hT⟩
  simp only [flow_zero,neg_zero,zero_div,exp_zero,mul_one] at he
  constructor
  · rw [← observable_max,observable_cover,Nat.cast_one]
    exact (le_abs_self _).trans (he 1 (Or.inl rfl) _)
  rw [← observable_max,observable_cover,Nat.cast_ofNat]
  exact (le_abs_self _).trans (he 2 (Or.inr rfl) _)

/-- Holding the modulation and damping constants fixed, the normalized
time of exponential damping can grow at most linearly with count. -/
theorem linear_ceiling (hk : Small κ) {p : Gas n} {δ : ℝ} (hδ : 0 < δ)
    (h₀ : δ ≤ ‖Z p 1‖) (hT : 0 ≤ T) (hA : 0 < A)
    (h : ∀ t ∈ Icc 0 T,
      ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ A*exp (-t)) :
    T ≤ 20*n + 2*log (A/δ) := by
  have he := h₀.trans (initial_bound hk hT hA.le h).1
  have hd : exp ((T-20*n)/2) ≤ A/δ := by
    rw [le_div_iff₀ hδ,mul_comm]
    rw [neg_div,exp_neg,←div_eq_mul_inv] at he
    exact (le_div_iff₀ (exp_pos _)).mp he
  linarith [(le_log_iff_exp_le (div_pos hA hδ)).mpr hd]

end Gases.RingGas.Maxwell.Turan
