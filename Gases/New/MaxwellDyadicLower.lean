module

public import Gases.New.MaxwellDyadicDrift
public import Gases.New.MaxwellDyadicCeiling

@[expose] public section
/-! No trajectory with a fixed, initially nonzero first mode and
uniform exponential damping of the force modes can approach the
joint Maxwellian at a rate faster than reciprocal time. This uses
the actual empirical measure, with no passage to a Vlasov limit. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Turan
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology

variable {n : ℕ} [NeZero n] {κ B T A : ℝ} {γ : ℝ → State n}

def deficit (γ : ℝ → State n) (T : ℝ) :=
  2*(1+T)*wasserstein equilibrium (cover (γ T))

omit [NeZero n] in
lemma deficit_nonneg (γ : ℝ → State n) (hT : 0 ≤ T) : 0 ≤ deficit γ T :=
  mul_nonneg (by positivity) (wasserstein_nonneg _)

lemma terminal_mode (γ : ℝ → State n) {t : ℝ} (ht : t ∈ Icc 0 T)
    {k : ℝ} (hk : k=1 ∨ k=2) (θ : ℝ) :
    |mode (free (terminal γ T) t).1 k θ| ≤ deficit γ T := by
  have he : free (terminal γ T) t = free (γ T) (t-T) := by
    unfold terminal free
    simp only [neg_smul,sub_smul]
    congr 1
    abel
  rw [he]
  apply (drift_bound _ hk θ _).trans
  apply mul_le_mul_of_nonneg_right _ (wasserstein_nonneg _)
  have hk' : |k| ≤ 2 := by rcases hk with rfl|rfl <;> norm_num
  have ht' : 1+|t-T| ≤ 1+T := by
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1]
  exact mul_le_mul hk' ht' (by positivity) (by norm_num)

lemma improve_deficit (hk : Small κ) (hg : Motion κ γ)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (ha : Damping γ A T) (hB : 0 ≤ B) (h : HalfBound γ B T) :
    HalfBound γ (B/4 + √(A*deficit γ T)) T := by
  intro t ht k hk' θ
  rw [add_mul]
  have hD := deficit_nonneg γ hT
  have hx : min (A*exp (-t)) (deficit γ T) ≤ √(A*deficit γ T)*exp (-t/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),sq (exp _),←Real.exp_add,
      show -t/2+-t/2 = -t by ring,sq]
    apply le_trans (mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (by positivity) (by positivity))
    exact le_of_eq (by ring)
  apply le_trans _ (add_le_add le_rfl hx)
  rcases le_total (A*exp (-t)) (deficit γ T) with hl|hl
  · rw [min_eq_left hl]
    exact (ha t ht k hk' θ).trans (le_add_of_nonneg_left (by positivity))
  rw [min_eq_right hl]
  linarith [terminal_mode γ ht hk' θ,modal_error hk hg hB h ht hk' θ,
    abs_sub_abs_le_abs_sub (mode (γ t).1 k θ) (mode (free (terminal γ T) t).1 k θ)]

lemma deficit_envelope (hk : Small κ) (hg : Motion κ γ)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (ha : Damping γ A T) :
    HalfBound γ (4/3*√(A*deficit γ T)) T := by
  let C := 4/3*√(A*deficit γ T)
  have hc : 0 ≤ C := by unfold C; positivity
  have H (j : ℕ) : HalfBound γ (C + (1/4)^j * A) T := by
    induction j with
    | zero =>
      intro t ht k hk' θ
      apply (ha t ht k hk' θ).trans
      exact mul_le_mul (by simp;exact hc) (exp_le_exp.mpr (by linarith [ht.1]))
        (exp_pos _).le (by positivity)
    | succ j ih =>
      have he := improve_deficit hk hg hT hA ha (by positivity) ih
      rw [show (C + (1/4)^j * A)/4 + √(A*deficit γ T) = C + (1/4)^(j+1)*A by
        unfold C;rw [pow_succ];ring] at he
      exact he
  have hh : Tendsto (fun j : ℕ => C + (1/4)^j*A) atTop (𝓝 C) := by
    have hx := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    simpa only [zero_mul,add_zero] using! (hx.mul_const A).const_add C
  intro t ht k hk' θ
  exact ge_of_tendsto (hh.mul_const (exp (-t/2)))
    (Eventually.of_forall fun j => H j t ht k hk' θ)

/-- The inverse-time lower bound requires only the actual mode estimates. -/
theorem inverse_lower (hk : Small κ) {p : Gas n} (hT : 0 ≤ T) (hA : 0 < A)
    (h : ∀ t ∈ Icc 0 T,
      ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ A*exp (-t)) :
    9*‖Z p 1‖^2 / (32*A*(1+T)) ≤ wasserstein equilibrium (physical hk T p) := by
  obtain ⟨x,rfl⟩ := cover_onto p
  let γ := fun t => flow hk t x
  have he := deficit_envelope hk (trajectory hk x) hT hA.le (lift_damping hk h) 0 ⟨le_rfl,hT⟩
  simp only [flow_zero,neg_zero,zero_div,exp_zero,mul_one] at he
  have hz : ‖Z (cover x) 1‖ ≤ 4/3*√(A*deficit γ T) := by
    rw [←observable_max,observable_cover,Nat.cast_one]
    exact (le_abs_self _).trans (he 1 (Or.inl rfl) _)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hA.le (deficit_nonneg γ hT))] at hh
  rw [physical_cover,div_le_iff₀ (by positivity)]
  unfold deficit γ at hh
  linarith

end Gases.RingGas.Maxwell.Turan
