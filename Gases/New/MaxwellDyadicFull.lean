module

public import Gases.Models

public import Gases.New.MaxwellDyadicEndpoint
public import Gases.New.MaxwellDyadicLower
public import Gases.New.MaxwellDyadicEcho

@[expose] public section
/-! Best common power estimate from the direct and the dyadic
constructions. The inverse-time dependence of the Wasserstein
distance is sharp throughout a window of length N^(2/9)/8. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {α ε κ : ℝ} {a : ℕ → ℝ} {n : ℕ}

theorem combined (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ U : Set (Gas n),
      Long.Relaxation hk ε (Long.extent α n) (bound α n) U := by
  rcases le_total α (2/7) with h|h
  · have he : exponent α = Long.decay α := max_eq_left (by linarith)
    filter_upwards [Long.powers hk hε hε' ha (by linarith)] with n hn
    intro inst
    obtain ⟨U,ho,hπ,hμ,hU⟩ := hn
    refine ⟨U,ho,hπ,hμ,fun p hp => ⟨(hU p hp).1,fun t ht =>
      ⟨((hU p hp).2 t ht).1,?_⟩⟩⟩
    apply ((hU p hp).2 t ht).2.trans
    have := ht.1
    rw [bound,he,Long.tolerance]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have he : exponent α = precision α := by
    rw [exponent,precision,max_eq_right (by linarith),min_eq_right (by linarith)]
  unfold bound
  rw [he]
  exact powers hk hε hε' ha ha'

theorem combined_predictions (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : 0 < α) (ha' : α < 1) :
    ∃ U : ∀ n : ℕ, Set (Gas n),
      (∀ᶠ n in atTop, ∀ [NeZero n], Long.Relaxation hk ε (Long.extent α n) (bound α n) (U n)) ∧
      PhysicalPredictions hk (fun n => U n ∩ level κ n) (Long.extent α) := by
  apply Long.select_family (combined hk hε hε' ha ha')
  · intro a h
    have he : 0 < exponent α := lt_of_lt_of_le (by linarith : 0 < (1-α)/5) (le_max_right _ _)
    have hh : Tendsto (fun n : ℕ => (n:ℝ)^(-exponent α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
    simpa only [zero_add,mul_zero] using! ((inverse_limit h).add hh).const_mul 16000
  intro n s t hs h
  unfold bound
  gcongr

lemma necessary [NeZero n] {hk : Small κ} {U : Set (Gas n)} {T t : ℝ}
    {err : ℝ → ℝ} (h : Long.Relaxation hk ε T err U)
    (hε : 0 < ε) {p : Gas n} (hp : p ∈ U) (ht : t ∈ Icc 0 T) :
    ε^2/(512*(1+t)) ≤ wasserstein equilibrium (physical hk t p) := by
  have he := h.2.2.2 _ hp
  have hh : ε/3 ≤ ‖Z p 1‖ := he.1.le.trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  apply le_trans _ (Turan.inverse_lower hk (p:=p) ht.1 (by norm_num : (0:ℝ)<16)
    (fun s hs => (he.2 s ⟨hs.1,hs.2.trans ht.2⟩).1))
  rw [show (32:ℝ)*16=512 by norm_num]
  have := ht.1
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [pow_le_pow_left₀ (by positivity) hh 2]

theorem two_sided (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ U : Set (Gas n),
      IsOpen U ∧
      (∀ σ : Equiv.Perm (Fin n), ∀ p : Gas n, relabel σ p ∈ U ↔ p ∈ U) ∧
      (∀ μ : Measure (Gas n), μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ) →
        ENNReal.ofReal (exp (-((200+10*|log ε|)/8)*(n:ℝ)^(1+α))) ≤ μ (U ∩ level κ n) ∧
        μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-((n:ℝ)^(1+α))/16))) ∧
      ∀ p ∈ U, ε/3 < (Z p 1).re ∧
        ∀ t ∈ Icc 0 ((n:ℝ)^α/8),
          ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ 16*exp (-t) ∧
          ε^2/(512*(1+t)) ≤ wasserstein equilibrium (physical hk t p) ∧
          wasserstein equilibrium (physical hk t p) ≤
            16000*(1/(1+t)+(n:ℝ)^(-(max (1/2-5*α/4) ((1-α)/5)))) := by
  filter_upwards [combined hk hε hε' ha ha'] with n hn
  intro hi
  obtain ⟨U,h⟩ := hn
  refine ⟨U,h.1,h.2.1,?_,fun p hp => ⟨(h.2.2.2 _ hp).1,fun t ht =>
    ⟨((h.2.2.2 _ hp).2 t ht).1,necessary h hε hp ht,((h.2.2.2 _ hp).2 t ht).2⟩⟩⟩
  intro μ hμ
  rw [Real.rpow_add (size_pos n),Real.rpow_one,
    show -((200+10*|log ε|)/8)*((n:ℝ)*(n:ℝ)^α) =
      -(200+10*|log ε|)*n*Long.extent α n by unfold Long.extent; ring,
    show -((n:ℝ)*(n:ℝ)^α)/16 = -(n:ℝ)*Long.extent α n/2 by unfold Long.extent; ring]
  exact h.2.2.1 μ hμ

theorem sharp_window (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : 0 < α) (ha' : α ≤ 2/9) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ U : Set (Gas n),
      Long.Relaxation hk ε (Long.extent α n) (fun t => 32000/(1+t)) U ∧
      ∀ p ∈ U, ∀ t ∈ Icc 0 ((n:ℝ)^α/8),
        ε^2/(512*(1+t)) ≤ wasserstein equilibrium (physical hk t p) := by
  filter_upwards [combined hk hε hε' ha (by linarith),
    (Long.growing ha).eventually (eventually_ge_atTop 2)] with n hn h₀
  intro hi
  obtain ⟨U,h⟩ := hn
  refine ⟨U,⟨h.1,h.2.1,h.2.2.1,fun p hp =>
    ⟨(h.2.2.2 _ hp).1,fun t ht => ⟨((h.2.2.2 _ hp).2 t ht).1,?_⟩⟩⟩,
    fun _ hp _ ht => necessary h hε hp ht⟩
  apply ((h.2.2.2 _ hp).2 t ht).2.trans
  have he : α ≤ exponent α :=
    le_trans (by linarith : α ≤ 1/2-5*α/4) (le_max_left _ _)
  have hp : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hh := Real.rpow_le_rpow_of_exponent_le hp he
  have ht' : 1+t ≤ (n:ℝ)^(exponent α) := by
    have hu : t ≤ (n:ℝ)^α/8 := ht.2
    linarith
  have hu := one_div_le_one_div_of_le (by linarith [ht.1] : 0 < 1+t) ht'
  rw [bound,Real.rpow_neg (Nat.cast_nonneg _),← one_div]
  linarith [show 32000/(1+t) = 32000*(1/(1+t)) by ring]

end Gases.RingGas.Maxwell.Dyadic
