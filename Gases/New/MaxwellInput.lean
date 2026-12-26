module

public import Gases.New.MaxwellCoupling
public import Gases.New.MaxwellSampling

@[expose] public section
/-! Strong convergence of the unprojected empirical transport cost,
the sample mean, the centered variance, and the available kinetic energy
per particle, under one common independent sequence law. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric Concentration
open scoped ENNReal NNReal Topology

lemma eventual_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂series, ∀ᶠ n in atTop, wasserstein equilibrium (draw n ω) < ε := by
  obtain ⟨k,hk⟩ := (approx_limit.eventually
    (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))).exists
  let F := approx k
  obtain ⟨D,hD,hd⟩ := grid_diameter F
  let β := max 0 (1-ε/4/D)
  have hb : 0 ≤ β := le_max_left _ _
  have hb' : β < 1 := max_lt zero_lt_one (by
    linarith [show 0 < ε/4/D by positivity])
  have he : (1-β)*D ≤ ε/4 := (le_div_iff₀ hD).mp
    (by linarith [show 1-ε/4/D ≤ β from le_max_right _ _])
  filter_upwards [eventually_fits F hb',empirical_lln (distort_meas F) (approx_integrable k)]
    with ω hω hll
  have hav : (∫ x, distort F x ∂equilibrium) < ε/4 := hk
  have hu : ∀ᶠ n in atTop, empirical (distort F) (draw n ω) < ε/2 :=
    hll.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hω,hu,eventually_ge_atTop 1] with n hn hn' hn₀
  haveI : NeZero n := ⟨by omega⟩
  apply (coupling_bound hn hb hD.le hd (approx_integrable k)).trans_lt
  change empirical (distort F) _ + _ + (∫ y, distort F y ∂equilibrium) < _
  linarith

theorem lln_transport : ∀ᵐ ω ∂series,
    Tendsto (fun n => wasserstein equilibrium (draw n ω)) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => eventual_close
    (show (0:ℝ)<1/(k+1:ℝ) by positivity))] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (wasserstein_nonneg _)]
  exact hn.trans hk

def wave (k θ : ℝ) (u : Angle) := cos (k*arg u + θ)

lemma wave_meas (k θ : ℝ) : Measurable (wave k θ) :=
  ((measurable_const.mul arg_meas).add_const θ).cos

lemma wave_mean {k : ℝ} (hk : k = 1 ∨ k = 2) (θ : ℝ) :
    (∫ a, wave k θ a ∂angular) = 0 := by
  let b := ((π/k:ℝ) : Angle)
  have h (u : Angle) : wave k θ (b+u) = -wave k θ u := by
    have H := phaseTest_shift hk θ 1 u
    rw [phaseTest,Real.exp_eq_exp,one_mul,one_mul] at H
    exact H
  have he := integral_add_left_eq_self (μ := angular) (wave k θ) b
  simp_rw [h,integral_neg] at he
  linarith

lemma lln_wave {k : ℝ} (hk : k = 1 ∨ k = 2) (θ : ℝ) :
    ∀ᵐ ω ∂series, Tendsto (fun n => mode (lift (draw n ω).1) k θ) atTop (𝓝 0) := by
  let f (z : Particle) := wave k θ z.1
  have hm : Measurable f := (wave_meas _ _).comp measurable_fst
  have hi : Integrable f equilibrium := (integrable_const (1:ℝ)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have he : (∫ z, f z ∂equilibrium) = 0 := by
    have hp : MeasurePreserving Prod.fst equilibrium angular := measurePreserving_fst
    have H := integral_map (μ := equilibrium) hp.measurable.aemeasurable
      (wave_meas k θ).aestronglyMeasurable
    rw [hp.map_eq,wave_mean hk] at H
    exact H.symm
  have h := empirical_lln hm hi
  rw [he] at h
  have e (ω : Sequence) (n : ℕ) :
      mode (lift (draw n ω).1) k θ = empirical f (draw n ω) := by
    rw [mode,empirical,avg,div_eq_inv_mul]
    rfl
  simpa only [e] using! h

lemma lln_power {k : ℝ} (hk : k = 1 ∨ k = 2) :
    ∀ᵐ ω ∂series, Tendsto (fun n => power (lift (draw n ω).1) k) atTop (𝓝 0) := by
  filter_upwards [lln_wave hk 0,lln_wave hk (-(π/2))] with ω h₁ h₂
  simpa only [power,zero_pow (by decide : 2 ≠ 0),add_zero]
    using (h₁.pow 2).add (h₂.pow 2)

theorem lln_available (κ : ℝ) : ∀ᵐ ω ∂series,
    Tendsto (fun n => available κ (lift (draw n ω).1)) atTop (𝓝 1) := by
  filter_upwards [lln_power (Or.inl rfl),lln_power (Or.inr rfl)] with ω h₁ h₂
  simpa only [available,contrast,sub_zero,mul_zero] using!
    (tendsto_const_nhds (x := (1:ℝ))).sub ((h₂.sub h₁).const_mul κ)

end Gases.RingGas.Maxwell
