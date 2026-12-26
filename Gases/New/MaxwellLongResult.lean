module

public import Gases.New.MaxwellLongPhysical

@[expose] public section
/-! Every exponent strictly below 2/5, including the claimed error
power, the two probability bounds and the physical-time consequences. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {α ε κ : ℝ} {a : ℕ → ℝ} {n : ℕ}

theorem powers_explicit (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : 0 < α) (ha' : α < 2/5) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ U : Set (Gas n),
      IsOpen U ∧
      (∀ σ : Equiv.Perm (Fin n), ∀ p : Gas n, relabel σ p ∈ U ↔ p ∈ U) ∧
      (∀ μ : Measure (Gas n), μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ) →
        ENNReal.ofReal (exp (-((200+10*|log ε|)/8)*(n:ℝ)^(1+α))) ≤ μ (U ∩ level κ n) ∧
        μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-((n:ℝ)^(1+α))/16))) ∧
      ∀ p ∈ U, ε/3 < (Z p 1).re ∧
        ∀ t ∈ Icc 0 ((n:ℝ)^α/8),
          ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ 16*exp (-t) ∧
          wasserstein equilibrium (physical hk t p) ≤
            4000*(1/(1+t)+(n:ℝ)^(-(1/2-5*α/4))) := by
  filter_upwards [powers hk hε hε' ha ha'] with n hn
  intro hi
  obtain ⟨U,ho,hu,hp,hd⟩ := hn
  refine ⟨U,ho,hu,?_,hd⟩
  intro μ hμ
  rw [Real.rpow_add (size_pos n),Real.rpow_one,
    show -((200+10*|log ε|)/8)*((n:ℝ)*(n:ℝ)^α) =
      -(200+10*|log ε|)*n*extent α n by unfold extent; ring,
    show -((n:ℝ)*(n:ℝ)^α)/16 = -(n:ℝ)*extent α n/2 by unfold extent; ring]
  exact hp μ hμ

lemma tolerance_limit (ha : Tendsto a atTop atTop) (ha' : α < 2/5) :
    Tendsto (fun n => tolerance α n (a n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)^(-decay α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (decay_pos ha')).comp tendsto_natCast_atTop_atTop
  simpa only [zero_add,mul_zero] using! ((inverse_limit ha).add hh).const_mul 4000

lemma tolerance_mono {t s : ℝ} (n : ℕ) (α : ℝ) (hs : 0 ≤ s) (h : s ≤ t) :
    tolerance α n t ≤ tolerance α n s := by
  unfold tolerance
  gcongr

lemma select_family {hk : Small κ} {b : ℕ → ℝ} {err : ℕ → ℝ → ℝ}
    (hu : ∀ᶠ n in atTop, ∀ [NeZero n], ∃ U : Set (Gas n), Relaxation hk ε (b n) (err n) U)
    (hd : ∀ a : ℕ → ℝ, Tendsto a atTop atTop → Tendsto (fun n => err n (a n)) atTop (𝓝 0))
    (hm : ∀ n s t, 0 ≤ s → s ≤ t → err n t ≤ err n s) :
    ∃ U : ∀ n : ℕ, Set (Gas n),
      (∀ᶠ n in atTop, ∀ [NeZero n], Relaxation hk ε (b n) (err n) (U n)) ∧
      PhysicalPredictions hk (fun n => U n ∩ level κ n) b := by
  obtain ⟨m,hh⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and hu)
  have h (n : ℕ) : ∃ U : Set (Gas n), m ≤ n → ∀ [NeZero n], Relaxation hk ε (b n) (err n) U := by
    by_cases h : m ≤ n
    · have hp : 1 ≤ n := (hh n h).1
      haveI : NeZero n := ⟨by omega⟩
      obtain ⟨U,hu⟩ := (hh n h).2
      exact ⟨U,fun _ _ => hu⟩
    exact ⟨∅,fun he => (h he).elim⟩
  choose U hU using h
  have he : ∀ᶠ n in atTop, ∀ [NeZero n], Relaxation hk ε (b n) (err n) (U n) :=
    eventually_atTop.2 ⟨m,hU⟩
  have hw : UniformWindow hk U b := by
    intro a ha _ k B L δ hδ
    filter_upwards [he,ha.eventually (eventually_ge_atTop 0),
      prediction_limit (hd a ha) k B L hδ] with n hn h₀ hi
    intro inst p hp t ht
    have hg := (hn.2.2.2 p hp).2 t ⟨h₀.trans ht.1,ht.2⟩
    exact hi _ (hg.2.trans (hm _ _ _ h₀ ht.1))
  refine ⟨U,he,hw.predictions (fun _ => inter_subset_left) ?_⟩
  filter_upwards [he] with n hn
  intro inst ρ hρ
  exact prepared hk hρ (hn.1.measurableSet.inter level_meas)
    ((ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le (hn.2.2.1 ρ hρ).1)
    (fun σ p => and_congr (hn.2.1 σ p) (level_perm σ κ p))

theorem powers_predictions (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : 0 < α) (ha' : α < 2/5) :
    ∃ U : ∀ n : ℕ, Set (Gas n),
      (∀ᶠ n in atTop, ∀ [NeZero n], Relaxation hk ε (extent α n) (tolerance α n) (U n)) ∧
      PhysicalPredictions hk (fun n => U n ∩ level κ n) (extent α) :=
  select_family (powers hk hε hε' ha ha') (fun _ h => tolerance_limit h ha')
    (fun n _ _ hs h => tolerance_mono n α hs h)

end Gases.RingGas.Maxwell.Long
