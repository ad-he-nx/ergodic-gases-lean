module

public import Gases.New.MaxwellProjection
public import Gases.New.RingCondition

@[expose] public section
/-! Equilibration, part 1: the empirical law converges in first
Wasserstein distance to Haar angles times standard normal velocities,
in probability under the actual microcanonical law. The conclusion
holds uniformly even when the total angle is fixed. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology
variable {n : ℕ} {κ ε : ℝ}

def away (n : ℕ) (ε : ℝ) : Set (Gas n) :=
  {p | ε ≤ wasserstein equilibrium p}

lemma away_meas (n : ℕ) (ε : ℝ) : MeasurableSet (away n ε) :=
  measurableSet_le measurable_const (wasserstein_cont equilibrium_moment).measurable

lemma corrected_concentration (κ : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => product n (corrected κ ⁻¹' away n ε)) atTop (𝓝 0) := by
  let f (n : ℕ) (ω : Sequence) := wasserstein equilibrium (corrected κ (draw n ω))
  have hm (n : ℕ) : Measurable (f n) :=
    (wasserstein_cont equilibrium_moment).measurable.comp
      ((corrected_meas κ).comp (draw_law n).measurable)
  have ht : TendstoInMeasure series f atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) (corrected_lln κ)
  have h := tendstoInMeasure_iff_dist.mp ht ε hε
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [←(draw_law n).map_eq,Measure.map_apply (draw_law n).measurable
    (corrected_meas κ (away_meas n ε))]
  apply congrArg series
  ext ω
  simp only [f,Real.dist_eq,sub_zero,abs_of_nonneg (wasserstein_nonneg _),mem_setOf_eq,
    mem_preimage,away]

/-- Every sequence of rare events for the independent sample stays rare
after changing the position law by the microcanonical tilt. -/
theorem rare_transfer (hk : Small κ) {S : ∀ n : ℕ, Set (Gas n)}
    (hm : ∀ n, MeasurableSet (S n))
    (h : Tendsto (fun n => product n (S n)) atTop (𝓝 0)) :
    Tendsto (fun n => tilted κ n (S n)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (128*exp (-t))) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero] using! ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 128)
  obtain ⟨t,ht₀,htδ⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds hδ))).exists
  let s := 8*t
  have hs : 0 ≤ s := mul_nonneg (by norm_num) ht₀
  let A := ENNReal.ofReal (128*exp (-s/8))
  let B := ENNReal.ofReal (4*exp (s/100))
  have ha : A < δ := by
    unfold A
    rw [show -s/8 = -t by unfold s; ring]
    exact htδ
  have hl : Tendsto (fun n => A + B * product n (S n)) atTop (𝓝 A) := by
    have hh := ENNReal.Tendsto.const_mul (a := B) h (Or.inr ENNReal.ofReal_ne_top)
    simpa only [mul_zero,add_zero] using! hh.const_add A
  filter_upwards [eventually_ge_atTop 3,hl.eventually (gt_mem_nhds ha)] with n hn hδ'
  haveI : NeZero n := ⟨by omega⟩
  exact (transfer hk hn (hm n) hs).trans (le_of_lt hδ')

theorem shell_concentration (hk : Small κ) (hε : 0 < ε) :
    Tendsto (fun n => shellLaw κ n (away n ε)) atTop (𝓝 0) := by
  have h := rare_transfer hk (S := fun n => corrected κ ⁻¹' away n ε)
    (fun n => corrected_meas κ (away_meas n ε)) (corrected_concentration κ hε)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  haveI : NeZero n := ⟨by omega⟩
  exact (corrected_law κ).measure_preimage (away_meas n ε).nullMeasurableSet

lemma root_bound (n : ℕ) (a : Angle) : ‖angleRoot n a‖ ≤ π/n := by
  let z := AddCircle.measurableEquivIco (2*π) (-π) a
  change ‖((z.val/n : ℝ) : Angle)‖ ≤ _
  apply QuotientAddGroup.norm_mk_le_norm.trans
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith [z.property.1,z.property.2]

lemma tune_gap [NeZero n] (γ : Angle) (p : Gas n) : gap (tune γ p) p ≤ π/n := by
  rw [gap,avg]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h (i : Fin n) : cost (label (tune γ p) i) (label p i) ≤ π/n := by
    change dist (angleRoot n (γ - J p) + p.1 i) (p.1 i) + dist (p.2 i) (p.2 i) ≤ _
    rw [dist_self,add_zero,dist_eq_norm,add_sub_cancel_right]
    exact root_bound _ _
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (size_pos n).ne']

lemma conditioned_bound [NeZero n] (γ : Angle) (h : π/n ≤ ε/2) :
    conditioned κ n γ (away n ε) ≤ shellLaw κ n (away n (ε/2)) := by
  rw [conditioned,Measure.map_apply (tune_meas γ) (away_meas n ε)]
  apply measure_mono
  intro p hp
  change ε ≤ wasserstein equilibrium (tune γ p) at hp
  change ε/2 ≤ wasserstein equilibrium p
  linarith [wasserstein_tri equilibrium_moment (tune γ p) p,tune_gap γ p]

/-- Uniform in the prescribed total angle, including every individual
fiber of zero unconditioned probability. -/
theorem uniform_concentration (hk : Small κ) (hε : 0 < ε) :
    Tendsto (fun n => ⨆ γ : Angle, conditioned κ n γ (away n ε)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (shell_concentration hk (show 0 < ε/2 by positivity)) (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_const_div_atTop_nhds_zero_nat π).eventually
      (gt_mem_nhds (show 0 < ε/2 by positivity))] with n hn hn'
  haveI : NeZero n := ⟨by omega⟩
  exact iSup_le fun γ => conditioned_bound γ hn'.le

/-- Part 1 of Theorem 1 in the normalized coordinates. Every ergodic
probability on the shell is singular to the microcanonical probability,
even as its empirical prediction concentrates at the Maxwellian. -/
theorem equilibrium_prediction (hk : Small κ) :
    (∀ n : ℕ, ∀ [NeZero n], 2 ≤ n →
      IsProbabilityMeasure (shellLaw κ n) ∧
      (∀ᵐ p ∂shellLaw κ n, p ∈ level κ n) ∧
      Dynamics.Preserves (shellLaw κ n) (physical hk) ∧
      ¬ Dynamics.SetErgodic (shellLaw κ n) (physical hk) ∧
      ∀ ν : Measure (Gas n), (∀ᵐ p ∂ν, p ∈ level κ n) → Dynamics.SetErgodic ν (physical hk) →
        ∃ B : Set (Gas n), MeasurableSet B ∧ shellLaw κ n B = 0 ∧ ∀ᵐ p ∂ν, p ∈ B) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => shellLaw κ n {p | ε ≤ wasserstein equilibrium p}) atTop (𝓝 0) ∧
      Tendsto (fun n => ⨆ γ : Angle, conditioned κ n γ {p | ε ≤ wasserstein equilibrium p})
        atTop (𝓝 0) := by
  refine ⟨?_,fun _ hε => ⟨shell_concentration hk hε,uniform_concentration hk hε⟩⟩
  intro n _ hn
  obtain ⟨hp,hs,_,he,hν⟩ := obstruction hn hk
  exact ⟨hp,hs,shell_invariant hk hn,he,hν⟩

end Gases.RingGas.Maxwell
