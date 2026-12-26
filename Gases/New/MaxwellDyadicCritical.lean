module

public import Gases.New.MaxwellDyadicQuantization

@[expose] public section
/-! The largest possible power in the sense of a supremum.
Sublinear powers are realized with positive conditional probabilities.
Superlinear powers fail even along subsequences of single states.
No claim of attainment of the endpoint is made. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology


variable {κ α A c δ : ℝ}

/-- The window lengths use the crossing-time units of the equations. -/
def exponents (hk : Small κ) : Set ℝ :=
  {α | 0 < α ∧ ∃ c A δ : ℝ, 0 < c ∧ 0 < A ∧ 0 < δ ∧
    ∃ᶠ n : ℕ in atTop, ∃ _hn : NeZero n, ∃ p ∈ level κ n, δ ≤ ‖Z p 1‖ ∧
      ∀ t ∈ Icc 0 (c*(n:ℝ)^α),
        ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ A*exp (-t)}

lemma too_long (ha : 1 < α) (hc : 0 < c) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, 20*(n:ℝ) + D < c*(n:ℝ)^α := by
  have hh := Long.growing (show 0 < α-1 by linarith)
  filter_upwards [hh.eventually (eventually_gt_atTop (21/c)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop D),
    eventually_ge_atTop (1:ℕ)] with n hn hd hm
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hm
  have hu := (div_lt_iff₀ hc).mp hn
  rw [Real.rpow_sub hp,Real.rpow_one,div_mul_eq_mul_div,lt_div_iff₀ hp] at hu
  linarith

theorem impossible (hk : Small κ) (ha : 1 < α) (hc : 0 < c) (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ p : Gas n, δ ≤ ‖Z p 1‖ →
      ∃ t ∈ Icc 0 (c*(n:ℝ)^α),
        A*exp (-t) < ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ := by
  filter_upwards [too_long ha hc (2*log (A/δ))] with n hn
  intro hi p hp
  by_contra! h
  exact hn.not_ge (Turan.linear_ceiling hk hδ hp (by positivity) hA h)

lemma attainable (hk : Small κ) (ha : 0 < α) (ha' : α < 1) : α ∈ exponents hk := by
  refine ⟨ha,1/8,16,1/6,by norm_num,by norm_num,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    combined hk (by norm_num : (0:ℝ)<1/2) le_rfl ha ha'] with n hn h
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨U,hU⟩ := h
  have hp := (ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le
    (hU.2.2.1 (shellLaw κ n) (Or.inl rfl)).1
  obtain ⟨p,hp',hl⟩ := nonempty_of_measure_ne_zero hp.ne'
  have he := hU.2.2.2 p hp'
  refine ⟨inferInstance,p,hl,?_,?_⟩
  · exact (show (1:ℝ)/6 ≤ (1/2)/3 by norm_num).trans
      (he.1.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  rw [show (1:ℝ)/8*(n:ℝ)^α = Long.extent α n by unfold Long.extent;ring]
  exact fun t ht => (he.2 t ht).1

theorem critical_power (hk : Small κ) : IsLUB (exponents hk) 1 := by
  constructor
  · rintro α ⟨_,c,A,δ,hc,hA,hδ,h⟩
    by_contra! ha
    obtain ⟨n,⟨hi,p,_,hp,hh⟩,hu⟩ := (h.and_eventually (impossible hk ha hc hA hδ)).exists
    obtain ⟨t,ht,he⟩ := @hu hi p hp
    exact he.not_ge (hh t ht)
  intro x hx
  by_contra! h
  have h₀ : 0 < (max x 0 + 1)/2 := by linarith [le_max_right x (0:ℝ)]
  have h₁ : (max x 0 + 1)/2 < 1 := by linarith [max_lt h (by norm_num : (0:ℝ)<1)]
  have h₂ : (max x 0 + 1)/2 ≤ x := hx (attainable hk h₀ h₁)
  linarith [le_max_left x (0:ℝ)]

end Gases.RingGas.Maxwell.Dyadic
