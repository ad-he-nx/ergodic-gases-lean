module

public import Gases.Models

public import Gases.New.MaxwellLabels

@[expose] public section
/-! Initial ensembles can be conditioned on either preparation, including
when the conserved angle was fixed before imposing the preparation. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

open Scattering
variable {κ ε c δ B L : ℝ} {a b : ℕ → ℝ} {k n : ℕ}
variable {ρ : Measure (Gas n)} {s : Set (Gas n)} {U : ∀ n : ℕ, Set (Gas n)}

lemma choice_prob [NeZero n] (hk : Small κ) (hρ : choiceLaw κ ρ) :
    IsProbabilityMeasure ρ := by
  rcases hρ with rfl|⟨γ,rfl⟩
  · exact shell_probability hk n
  exact conditioned_prob hk γ

lemma prepared [NeZero n] (hk : Small κ) (hρ : choiceLaw κ ρ)
    (hs : MeasurableSet s) (hp : 0 < ρ s)
    (hc : ∀ σ p, relabel σ p ∈ s ↔ p ∈ s) :
    Ensemble s (preparedLaw ρ s) := by
  haveI := choice_prob hk hρ
  have he := exchange_choice hk hρ
  refine ⟨⟨?_⟩,fun σ => ?_,Measure.ae_smul_measure (ae_restrict_mem hs) _⟩
  · rw [preparedLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,ENNReal.inv_mul_cancel hp.ne' (measure_ne_top _ _)]
  · suffices H : MeasurePreserving (relabel σ) (ρ.restrict s) (ρ.restrict s) from H.smul_measure _
    refine ⟨relabel_meas σ,?_⟩
    ext t ht
    have hh : relabel σ ⁻¹' s = s := Set.ext fun p => hc σ p
    rw [Measure.map_apply (relabel_meas σ) ht,Measure.restrict_apply (relabel_meas σ ht),
      Measure.restrict_apply ht,← (he σ).measure_preimage (ht.inter hs).nullMeasurableSet,
      preimage_inter,hh]

theorem logarithmic_ensemble (h : Scattering.Data κ ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ ρ : Measure (Gas n), choiceLaw κ ρ →
      Ensemble (ballSet h.initial κ n) (preparedLaw ρ (ballSet h.initial κ n)) := by
  filter_upwards [h.probability] with n hn
  intro inst ρ hρ
  have hpos := (ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le (hn ρ hρ).1
  have hm : MeasurableSet (ballSet h.initial κ n) :=
    level_meas.inter (open_test h.moment _).measurableSet
  exact prepared h.small hρ hm hpos (fun σ p => ball_perm σ h p)

theorem PowerSelection.ensemble [NeZero n] {hk : Small κ}
    (hu : PowerSelection hk ε s) (hρ : choiceLaw κ ρ) :
    Ensemble s (preparedLaw ρ (s ∩ level κ n)) := by
  have hpos := (ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le (hu.2.2.1 ρ hρ).1
  have h := prepared hk hρ (hu.1.measurableSet.inter level_meas) hpos
    (fun σ p => and_congr (hu.2.1 σ p) (level_perm σ κ p))
  exact ⟨h.probability,h.exchange,h.support.mono fun _ h => h.1⟩

theorem UniformWindow.labels {hk : Small κ} (hw : UniformWindow hk U b)
    (ha : Tendsto a atTop atTop) (hab : ∀ᶠ n in atTop, a n ≤ b n)
    (k : ℕ) (B L : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ ρ : Measure (Gas n), Ensemble (U n) ρ →
      ∀ t ∈ Icc (a n) (b n), ∀ i : Fin k ↪ Fin n, ∀ F, Reads F B L →
      |(∫ p, observe F (physical hk t p) i ∂ρ) - ∫ y, F y ∂iid k| < δ := by
  filter_upwards [hw a ha hab k B L (δ/2) (by positivity)] with n hn
  intro inst ρ hρ t ht i F hF
  haveI := hρ.probability
  exact (hρ.exchange.prediction hF (physical_cont hk t).measurable
    (fun σ p => relabel_physical hk σ p t)
    (hρ.support.mono fun p hp => hn p hp t ht) i).trans_lt (by linarith)

end Gases.RingGas.Maxwell
