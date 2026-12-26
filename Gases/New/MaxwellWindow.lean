module

public import Gases.New.MaxwellRescale
public import Gases.New.MaxwellTransfer

@[expose] public section
/-! A genuinely N-independent Maxwellian preparation. All sufficiently
late shears have N^{-1/4} neighborhoods with probability ≥ exp(-5N),
uniformly over total angles. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε T κ : ℝ} {n : ℕ} [NeZero n]

lemma terminal_shell (hr : 100000 ≤ r) (hM : moment₁₀ ≤ r) (hn : (n:ℝ)=r^80)
    (hr' : r=(n:ℝ)^(1/80:ℝ)) (hN : 3 ≤ n) (hk : Small κ)
    (he : |ε| ≤ 1) (ht : 4 ≤ T) (hT : log (n:ℝ) / 4 ≤ T) :
    ENNReal.ofReal (exp (-5*n)) ≤ shellLaw κ n
      {p | wasserstein (freeLaw ε T) p + π/n < (n:ℝ)^(-(1/4:ℝ))} := by
  haveI := freeLaw_prob he T
  have hw : Continuous (wasserstein (n := n) (freeLaw ε T)) :=
    wasserstein_cont (freeLaw_moment he T)
  let A : Set (Gas n) := {p | wasserstein (freeLaw ε T) p + π/n < (n:ℝ)^(-(1/4:ℝ))}
  have hm : MeasurableSet A := measurableSet_lt (hw.measurable.add measurable_const) measurable_const
  let S := corrected κ ⁻¹' A
  have hs : MeasurableSet S := corrected_meas κ hm
  obtain ⟨L⟩ := choose_tags (μ := freeLaw ε T) (by linarith : 10 ≤ r) n
  have h : ENNReal.ofReal (exp (-4*n)) ≤ product n S := by
    rw [← (rearrange n).map_eq,Measure.map_apply (rearrange n).measurable hs]
    exact (L.good_size he).trans (measure_mono fun z hz =>
      L.corrected_close hr hM hn hr' hk he ht hT hz)
  change _ ≤ shellLaw κ n A
  rw [← (corrected_law κ).map_eq,Measure.map_apply (corrected_meas κ) hm]
  apply le_trans _ (tilted_ge hk hN hs)
  rw [show -5*(n:ℝ) = -(n:ℝ)+ -4*n by ring, Real.exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  exact mul_le_mul_right h _

theorem terminal_lower (hk : Small κ) (he : |ε| ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ T : ℝ, log (n:ℝ)/4 ≤ T →
    ∀ μ : Measure (Gas n), μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ) →
    ENNReal.ofReal (exp (-5*n)) ≤ μ {p | wasserstein (freeLaw ε T) p < (n:ℝ)^(-(1/4:ℝ))} := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/80:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/80)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (3:ℕ),ht.eventually (eventually_ge_atTop 100000),
    ht.eventually (eventually_ge_atTop moment₁₀),hl.eventually (eventually_ge_atTop 16)]
    with n hn hr hM hL
  intro hn₀ T hT μ hμ
  haveI := freeLaw_prob he T
  have h₀ : (n:ℝ) = ((n:ℝ)^(1/80:ℝ))^80 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have h := terminal_shell hr hM h₀ rfl hn hk he (by linarith) hT
  rcases hμ with rfl|⟨γ,rfl⟩
  · apply h.trans (measure_mono ?_)
    intro p hp
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity : 0 ≤ π/(n:ℝ))) hp
  rw [conditioned,Measure.map_apply (tune_meas γ)
    (measurableSet_lt (wasserstein_cont (freeLaw_moment he T)).measurable measurable_const)]
  apply h.trans (measure_mono ?_)
  intro p hp
  apply lt_of_le_of_lt (wasserstein_tri (freeLaw_moment he T) (tune γ p) p)
  rw [add_comm]
  exact lt_of_le_of_lt (add_le_add le_rfl (tune_gap γ p)) hp

theorem terminal_probability (hk : Small κ) (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ T : ℝ, log (n:ℝ)/4 ≤ T →
    ∀ μ : Measure (Gas n), μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ) →
    ENNReal.ofReal (exp (-100*n)) ≤ μ {p | wasserstein (freeLaw ε T) p < (n:ℝ)^(-(1/4:ℝ))} := by
  filter_upwards [terminal_lower hk (show |ε| ≤ 1 by rw [abs_of_pos he];linarith)] with n h
  intro hn T hT μ hμ
  exact le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [size_pos n])))
    (h T hT μ hμ)

end Gases.RingGas.Maxwell
