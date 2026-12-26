module

public import Gases.New.RingLiouville
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section
/-! The invariant thin slabs identify the invariant energy-shell law at
this particular energy, without an exceptional set of energies. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
variable [NeZero n]

def band (n : ℕ) (κ δ : ℝ) :=
  {p : Gas n | energy κ (sectionMap p) ∈ Ico ((n:ℝ)/2) ((n:ℝ)/2 + δ)}

lemma band_meas (n : ℕ) (κ δ : ℝ) : MeasurableSet (band n κ δ) := by
  have E : Continuous (energy (n := n) κ) := by unfold energy potential W; fun_prop
  have h : Measurable (sectionMap (n := n)) :=
    (lift_meas.comp measurable_fst).prodMk measurable_snd
  exact h (E.measurable measurableSet_Ico)

lemma band_invariant (hk : Small κ) (s δ : ℝ) :
    physical hk s ⁻¹' band n κ δ = band n κ δ := by
  ext p
  have he := (trajectory hk (sectionMap p)).conserve_energy s 0
  simp only [flow_zero] at he
  change energy κ (sectionMap (cover (flow hk s (sectionMap p)))) ∈ Ico ((n:ℝ)/2) ((n:ℝ)/2+δ) ↔
    energy κ (sectionMap p) ∈ Ico ((n:ℝ)/2) ((n:ℝ)/2+δ)
  rw [energy_compatible (cover_section _),he]

lemma band_preserves (hk : Small κ) (s δ : ℝ) :
    MeasurePreserving (physical hk s) ((ambient n).restrict (band n κ δ))
      ((ambient n).restrict (band n κ δ)) := by
  have H := ambient_preserves (n:=n) hk s
  refine ⟨H.measurable,?_⟩
  have eq := Measure.restrict_map (μ := ambient n) H.measurable (band_meas n κ δ)
  rw [H.map_eq,band_invariant hk s δ] at eq
  exact eq.symm

def SlabLimit (κ : ℝ) (n : ℕ) :=
  ∃ c > (0:ℝ), ∀ f : Gas n → ℝ, Continuous f →
    Tendsto (fun δ => (∫ p in band n κ δ, f p ∂ambient n) / δ) (𝓝[>] (0:ℝ))
      (𝓝 (c * ∫ p, f p ∂shellLaw κ n))

theorem invariant_of_limit (hk : Small κ) (L : SlabLimit κ n) :
    Dynamics.Preserves (shellLaw κ n) (physical hk) := by
  haveI := shell_probability hk n
  intro t
  have C := physical_cont (n:=n) hk t
  refine ⟨C.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  obtain ⟨c,hc,h⟩ := L
  rw [integral_map C.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  apply mul_left_cancel₀ hc.ne'
  have r := h (fun p => f (physical hk t p)) (f.continuous.comp C)
  have he (δ : ℝ) :
      (∫ p in band n κ δ, f (physical hk t p) ∂ambient n) =
        ∫ p in band n κ δ, f p ∂ambient n := by
    rw [← integral_map C.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      (band_preserves hk t δ).map_eq]
  simp_rw [he] at r
  exact tendsto_nhds_unique r (h f f.continuous)

end Gases.RingGas
