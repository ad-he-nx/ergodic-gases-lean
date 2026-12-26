module

public import Gases.New.MaxwellEquilibriumLabels

@[expose] public section
/-! The finite-observation corollaries in actual physical time.
Each angle conditioning is equivariant under rotation. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

open Scattering
variable {κ ε c δ B L : ℝ} {a b : ℕ → ℝ} {k n : ℕ}

/-- A simultaneous rotation by u maps the conditional law at γ to the
conditional law at γ + Nu, for every γ. -/
theorem rotation_covariance [NeZero n] (hk : Small κ) (u γ : Angle) :
    MeasurePreserving (rotateGas u) (conditioned κ n γ) (conditioned κ n (γ + n • u)) := by
  have he : rotateGas u ∘ tune γ = tune (γ + n • u) ∘ (rotateGas (n := n) u) := by
    funext p
    have hh : J (rotateGas u p) = n • u + J p := shift_total p.1 u
    rw [Function.comp_apply,Function.comp_apply,tune,tune,hh,rotate_add,rotate_add,
      show γ + n • u - (n • u + J p) = γ - J p by abel,add_comm]
  have hu := rotate_invariant (n := n) hk u
  refine ⟨hu.measurable,?_⟩
  rw [conditioned,Measure.map_map hu.measurable (tune_meas _),he,
    ← Measure.map_map (tune_meas _) hu.measurable,hu.map_eq]
  rfl

theorem residual_rotation [NeZero n] (hk : Small κ) {u : Angle} (hu : n • u = 0)
    (γ : Angle) : MeasurePreserving (rotateGas u) (conditioned κ n γ) (conditioned κ n γ) := by
  simpa only [hu,add_zero] using! rotation_covariance (n := n) hk u γ

/-- The factor relating physical time to the equation in angular coordinates. -/

def PhysicalPredictions (hk : Small κ) (S : ∀ n : ℕ, Set (Gas n)) (b : ℕ → ℝ) : Prop :=
  ∀ density : ℝ, 0 < density →
  ∀ a : ℕ → ℝ, Tendsto a atTop atTop → (∀ᶠ n in atTop, a n ≤ b n) →
  ∀ k : ℕ, ∀ B L δ : ℝ, 0 < δ →
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    let scale := crossing density n
    let I := Icc (scale * a n) (scale * b n)
    (∀ p ∈ S n, ∀ t ∈ I, Prediction k B L δ (physical hk (t/scale) p)) ∧
    ∀ ρ : Measure (Gas n), choiceLaw κ ρ →
      Ensemble (S n) (preparedLaw ρ (S n)) ∧
      ∀ t ∈ I, ∀ i : Fin k ↪ Fin n, ∀ F, Reads F B L →
        |(∫ p, observe F (physical hk (t/scale) p) i ∂preparedLaw ρ (S n)) -
          ∫ y, F y ∂iid k| < δ

variable {hk : Small κ} {U S : ∀ n : ℕ, Set (Gas n)}

theorem UniformWindow.predictions (hw : UniformWindow hk U b)
    (hs : ∀ n, S n ⊆ U n) (hp : ∀ᶠ n in atTop, ∀ [NeZero n],
      ∀ ρ : Measure (Gas n), choiceLaw κ ρ → Ensemble (S n) (preparedLaw ρ (S n))) :
    PhysicalPredictions hk S b := by
  intro density hd a ha hab k B L δ hδ
  filter_upwards [hp, hw a ha hab k B L δ hδ, hw.labels ha hab k B L hδ] with n hn hu hv
  intro inst
  have hp : 0 < crossing density n := by
    have := size_pos n
    unfold crossing
    positivity
  have ht (t : ℝ) (ht : t ∈ Icc (crossing density n * a n) (crossing density n * b n)) :
      t/crossing density n ∈ Icc (a n) (b n) :=
    ⟨(le_div_iff₀ hp).mpr (by rw [mul_comm];exact ht.1),
      (div_le_iff₀ hp).mpr (by rw [mul_comm];exact ht.2)⟩
  refine ⟨fun p h t h' => hu p (hs n h) _ (ht t h'),fun ρ hρ => ?_⟩
  have H := hn ρ hρ
  exact ⟨H,fun t h => hv _ ⟨H.probability,H.exchange,H.support.mono fun _ h => hs n h⟩ _
    (ht t h)⟩

theorem logarithmic_predictions (h : Scattering.Data κ ε) (hc : c < 1/8) :
    PhysicalPredictions h.small (ballSet h.initial κ) (fun n => c * log (n:ℝ)) :=
  (logarithmic_window h hc).predictions (fun _ => Subset.rfl) (logarithmic_ensemble h)

theorem power_predictions (hk : Small κ) (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ U : ∀ n : ℕ, Set (Gas n),
      (∀ᶠ n in atTop, ∀ [NeZero n], PowerSelection hk ε (U n)) ∧
      PhysicalPredictions hk (fun n => U n ∩ level κ n) window := by
  obtain ⟨U,hu,hw⟩ := power_family hk he he'
  refine ⟨U,hu,hw.predictions (fun _ => inter_subset_left) ?_⟩
  filter_upwards [hu] with n hn
  intro inst ρ hρ
  have hm := hn.1.measurableSet.inter (level_meas (κ := κ))
  have hs := hn.ensemble hρ
  exact ⟨hs.probability,hs.exchange,Measure.ae_smul_measure (ae_restrict_mem hm) _⟩

end Gases.RingGas.Maxwell
