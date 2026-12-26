module

public import Gases.New.MaxwellWindows

@[expose] public section
/-! The two preparations admit uniform time-window limits, including
bounded Lipschitz tests on every fixed number of distinct labels.
The preparation can be chosen before the window and the tests. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

open Scattering
variable {κ ε c δ B L : ℝ} {a b d : ℕ → ℝ} {k n : ℕ}

def PowerSelection (hk : Small κ) (ε : ℝ) [NeZero n] (U : Set (Gas n)) : Prop :=
  IsOpen U ∧
  (∀ σ : Equiv.Perm (Fin n), ∀ p : Gas n, relabel σ p ∈ U ↔ p ∈ U) ∧
  (∀ μ : Measure (Gas n), choiceLaw κ μ →
    ENNReal.ofReal (exp (-((200+10*|log ε|)/8)*(n:ℝ)^(4/3:ℝ))) ≤ μ (U ∩ level κ n) ∧
    μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-((n:ℝ)^(4/3:ℝ))/16))) ∧
  ∀ p ∈ U, ε/3 < (Z p 1).re ∧
    ∀ t ∈ Icc 0 (window n),
      ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ 16*exp (-t) ∧
      wasserstein equilibrium (physical hk t p) ≤ rate n t

variable {hk : Small κ} {U : ∀ n : ℕ, Set (Gas n)}

lemma interval_rate (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => rate n (a n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/12:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/12)).comp tendsto_natCast_atTop_atTop
  simpa only [zero_add,mul_zero] using! ((inverse_limit ha).add hh).const_mul 1300

lemma interval_bound {t s : ℝ} (n : ℕ) (hs : 0 ≤ s) (h : s ≤ t) :
    rate n t ≤ rate n s := by
  unfold rate
  gcongr

lemma cube_root_window (hu : ∀ᶠ n in atTop, ∀ [NeZero n], PowerSelection hk ε (U n)) :
    UniformWindow hk U window := by
  intro a ha _ k B L δ hδ
  filter_upwards [hu,ha.eventually (eventually_ge_atTop 0),
    prediction_limit (interval_rate ha) k B L hδ] with n hn h₀ hi
  intro inst p hp t ht
  have hg := (hn.2.2.2 p hp).2 t ⟨h₀.trans ht.1,ht.2⟩
  exact hi _ (hg.2.trans (interval_bound n h₀ ht.1))

lemma power_family (hk : Small κ) (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ U : ∀ n : ℕ, Set (Gas n),
      (∀ᶠ n in atTop, ∀ [NeZero n], PowerSelection hk ε (U n)) ∧ UniformWindow hk U window := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and (power_window hk he he'))
  have h (n : ℕ) : ∃ U : Set (Gas n), m ≤ n → ∀ [NeZero n], PowerSelection hk ε U := by
    by_cases h : m ≤ n
    · have hp : 1 ≤ n := (hm n h).1
      haveI : NeZero n := ⟨by omega⟩
      obtain ⟨U,hu⟩ := (hm n h).2
      exact ⟨U,fun _ _ => hu⟩
    exact ⟨∅,fun he => (h he).elim⟩
  choose U hU using h
  have he : ∀ᶠ n in atTop, ∀ [NeZero n], PowerSelection hk ε (U n) :=
    eventually_atTop.2 ⟨m,hU⟩
  exact ⟨U,he,cube_root_window he⟩

lemma power_rate [NeZero n] {u : Set (Gas n)} (h : PowerSelection hk ε u)
    {p : Gas n} (hp : p ∈ u) {t : ℝ} (ht : t ∈ Icc ((n:ℝ)^(1/12:ℝ)) (window n)) :
    wasserstein equilibrium (physical hk t p) ≤ 2600*(n:ℝ)^(-(1/12:ℝ)) := by
  have hn := size_pos n
  have hr : 0 < (n:ℝ)^(1/12:ℝ) := by positivity
  apply ((h.2.2.2 p hp).2 t ⟨hr.le.trans ht.1,ht.2⟩).2.trans
  rw [rate,rpow_neg hn.le]
  have hb : 1/(1+t) ≤ ((n:ℝ)^(1/12:ℝ))⁻¹ := by
    rw [←one_div]
    exact one_div_le_one_div_of_le hr (by linarith [ht.1])
  linarith

theorem UniformWindow.physical_time (h : UniformWindow hk U b)
    {scale : ℕ → ℝ} (hL : ∀ᶠ n in atTop, 0 < scale n)
    (ha : Tendsto a atTop atTop) (hab : ∀ᶠ n in atTop, a n ≤ b n)
    (k : ℕ) (B L : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ p ∈ U n,
      ∀ t ∈ Icc (scale n * a n) (scale n * b n),
        Prediction k B L δ (physical hk (t/scale n) p) := by
  filter_upwards [hL,h a ha hab k B L δ hδ] with n hn hu
  intro inst p hp t ht
  exact hu p hp _ ⟨(le_div_iff₀ hn).mpr (by rw [mul_comm];exact ht.1),
    (div_le_iff₀ hn).mpr (by rw [mul_comm];exact ht.2)⟩

end Gases.RingGas.Maxwell
