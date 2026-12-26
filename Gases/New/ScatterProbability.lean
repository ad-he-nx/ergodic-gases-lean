module

public import Gases.New.ScatterPrepared

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

namespace Data
variable (h : Data κ ε)

theorem probability :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ ρ : Measure (Gas n), choiceLaw κ ρ →
      ENNReal.ofReal (exp (-5*n)) ≤ ρ (ballSet h.initial κ n) ∧
      ρ (ballSet h.initial κ n) ≤ ENNReal.ofReal (128*exp (-(n:ℝ)*ε^2/128)) := by
  have he := h.pos
  filter_upwards [terminal_lower h.small h.unit,enough_time κ ε,eventually_ge_atTop 3,
    radius_limit.eventually (gt_mem_nhds (show (0:ℝ)<ε/12 by positivity))]
    with n H L hn hr
  intro inst ρ hρ
  constructor
  · haveI := freeLaw_prob h.unit (horizon n)
    let S := {p : Gas n | wasserstein (freeLaw ε (horizon n)) p < (n:ℝ)^(-(1/4:ℝ))}
    have hs : MeasurableSet S := (open_test (freeLaw_moment h.unit (horizon n)) _).measurableSet
    apply (H (horizon n) le_rfl ρ hρ).trans
    have hg := hρ.invariant h.small (by omega) (horizon n)
    rw [←hg.measure_preimage hs.nullMeasurableSet]
    apply measure_mono_ae
    filter_upwards [hρ.support h.small (by omega)] with p hp
    intro ht
    exact ⟨hp,(h.backward p (horizon_pos n) ht).trans_le L⟩
  · apply le_trans _ (alignment_probability h.small hn h.pos ρ hρ)
    exact measure_mono fun p hp => h.initial_bias hp hr.le
lemma mean_zero : (∫ p, p.2 ∂h.initial) = 0 := by
  by_contra hne
  have ha := abs_pos.mpr hne
  obtain ⟨n,hn,hn',hn''⟩ := (h.probability.and
    ((eventually_ge_atTop (1:ℕ)).and (radius_limit.eventually (gt_mem_nhds ha)))).exists
  haveI : NeZero n := ⟨by omega⟩
  have hpos := (ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le
    (hn (shellLaw κ n) (Or.inl rfl)).1
  obtain ⟨p,hp⟩ := nonempty_of_measure_ne_zero hpos.ne'
  have hi : Integrable (fun p : Particle => p.2) h.initial := by
    exact (integrable_norm_iff (by fun_prop : AEStronglyMeasurable
      (fun p : Particle => p.2) h.initial)).mp h.moment
  have hb := (empirical_bound h.moment p hi (fun x y => by
    rw [cost,Real.dist_eq];exact le_add_of_nonneg_left dist_nonneg)).trans_lt hp.2
  have hm : (∑ i, p.2 i) = 0 := hp.1.1
  simp only [empirical,label,avg,hm,zero_div,zero_sub,abs_neg] at hb
  exact hn''.not_ge hb.le

end Data
end Gases.RingGas.Scattering

