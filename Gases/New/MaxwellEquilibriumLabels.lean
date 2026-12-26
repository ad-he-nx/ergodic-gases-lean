module

public import Gases.New.MaxwellEnsemble

@[expose] public section
/-! Marginals at equilibrium. The estimates are uniform over times,
assignments of distinct labels, and every prescribed total angle. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

open Scattering
variable {κ ε δ B L : ℝ} {n k : ℕ} {ρ : Measure (Gas n)}
variable {F : (Fin k → Particle) → ℝ}

lemma choice_rare (hk : Small κ) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : Measure (Gas n), choiceLaw κ ρ → ρ.real (away n ε) < δ := by
  have hp := ENNReal.ofReal_pos.mpr hd
  filter_upwards [(shell_concentration hk he).eventually (gt_mem_nhds hp),
    (uniform_concentration hk he).eventually (gt_mem_nhds hp)] with n hn hu
  intro ρ hρ
  have h : ρ (away n ε) < ENNReal.ofReal δ := by
    rcases hρ with rfl|⟨γ,rfl⟩
    · exact hn
    · exact lt_of_le_of_lt (le_iSup (fun γ => conditioned κ n γ (away n ε)) γ) hu
  exact lt_of_lt_of_eq ((ENNReal.toReal_lt_toReal
    (h.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr h) (ENNReal.toReal_ofReal hd.le)

lemma settled_threshold (k : ℕ) (B L : ℝ) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ p : Gas n,
      p ∉ away n r → Prediction k B L δ p := by
  let r := δ/(2*(1+|(k:ℝ)*L|))
  have hr : 0 < r := by unfold r; positivity
  have hh : k*L*r ≤ δ/2 := by
    apply (mul_le_mul_of_nonneg_right (le_abs_self _) hr.le).trans
    unfold r
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ht := ((tendsto_const_div_atTop_nhds_zero_nat ((k:ℝ)*(k-1))).mul_const B)
  rw [zero_mul] at ht
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_ge_atTop k,ht.eventually
    (gt_mem_nhds (show 0 < δ/2 by positivity))] with n hn hc
  intro inst p hp
  have hu : wasserstein equilibrium p < r := not_le.mp hp
  have hl : r < δ := by
    unfold r
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg ((k:ℝ)*L)]
  refine ⟨hu.trans hl,fun F hF => ?_⟩
  have hL := hF.2.1
  apply (observations_maxwell p hn hF).trans_lt
  exact lt_of_lt_of_eq (add_lt_add_of_lt_of_le hc
    ((mul_le_mul_of_nonneg_left hu.le (by positivity : 0 ≤ (k:ℝ)*L)).trans hh)) (by ring)

lemma labels_bound [IsProbabilityMeasure ρ] (hρ : Exchangeable ρ) (hF : Reads F B L)
    (i : Fin k ↪ Fin n)
    (hu : ∀ p : Gas n, p ∉ away n ε → Prediction k B L δ p) (hd : 0 < δ) :
    |(∫ p, observe F p i ∂ρ) - ∫ y, F y ∂iid k| ≤
      δ + ρ.real (away n ε) * (2*|B|) := by
  have hi := hF.sample_int (ρ := ρ) measurable_id
  let C := ∫ y, F y ∂iid k
  let f (p : Gas n) := sampleDistinct (observe F p)
  have he : |(∫ p, f p ∂ρ) - C| ≤ δ + ρ.real (away n ε) * (2*|B|) := by
    have hu' (p : Gas n) :
        ‖f p - C‖ ≤ δ + (away n ε).indicator (fun _ => 2*|B|) p := by
      rw [Real.norm_eq_abs]
      by_cases hp : p ∈ away n ε
      · rw [indicator_of_mem hp]
        apply (abs_sub _ _).trans
        unfold f C
        linarith [hF.sample_bound p,hF.target_bound,le_abs_self B]
      · rw [indicator_of_notMem hp,add_zero]
        exact ((hu p hp).2 F hF).le
    have hg := (integrable_const (μ := ρ) (2*|B|)).indicator (away_meas n ε)
    have h := norm_integral_le_of_norm_le (f := fun p => f p-C)
      ((integrable_const δ).add hg) (ae_of_all _ hu')
    have hf : Integrable f ρ := hi
    simpa only [Real.norm_eq_abs,Pi.add_apply,integral_sub hf (integrable_const _),
      integral_add (integrable_const _) hg,integral_const,probReal_univ,one_smul,
      integral_indicator_const _ (away_meas n ε),smul_eq_mul,one_mul] using h
  have ha := hρ.average hF measurable_id (fun _ _ => rfl) i
  simp only [id_eq] at ha
  rw [ha]
  exact he

theorem equilibrium_labels (hk : Small κ) (k : ℕ) (B L : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ ρ : Measure (Gas n), choiceLaw κ ρ →
      ∀ t : ℝ, ∀ i : Fin k ↪ Fin n, ∀ F, Reads F B L →
      |(∫ p, observe F (physical hk t p) i ∂ρ) - ∫ y, F y ∂iid k| < δ := by
  obtain ⟨r,hr,h⟩ := settled_threshold k B L (show 0 < δ/2 by positivity)
  have hm := choice_rare hk hr (show 0 < δ/(2*(1+2*|B|)) by positivity)
  filter_upwards [eventually_ge_atTop 2,h,hm] with n hn hu hv
  intro inst ρ hρ t i F hF
  haveI := choice_prob hk hρ
  have ha := hρ.invariant hk hn t
  rw [← integral_map (f := fun p => observe F p i) ha.aemeasurable
    (hF.observable_cont i).aestronglyMeasurable,ha.map_eq]
  apply (labels_bound (exchange_choice hk hρ) hF i hu (by positivity)).trans_lt
  have hb := (lt_div_iff₀ (by positivity : 0 < 2*(1+2*|B|))).mp (hv ρ hρ)
  linarith [show 0 ≤ ρ.real (away n r) from measureReal_nonneg]

end Gases.RingGas.Maxwell
