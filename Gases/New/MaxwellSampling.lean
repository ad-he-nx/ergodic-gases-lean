module

public import Gases.New.MaxwellCone
public import Gases.New.ConcentrationTail

@[expose] public section
/-! Exact Gaussian sampling and a uniform comparison of rare events
before and after the position-density tilt. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric Concentration
open scoped ENNReal NNReal Topology
variable {n : ℕ} {κ : ℝ}

def tilted (κ : ℝ) (n : ℕ) := (positionsLaw κ n).prod (normals n)

variable [NeZero n]

def project (κ : ℝ) (p : Gas n) := sample κ (p.1,center p.2)

lemma project_meas (κ : ℝ) : Measurable (project (n := n) κ) :=
  (sample_meas κ).comp (measurable_fst.prodMk (center_cont.measurable.comp measurable_snd))

omit [NeZero n] in
lemma scale_sample (κ : ℝ) (x : Positions n) {r : ℝ} (hr : 0 < r) (v : Hyper n) :
    sample κ (x,r • v) = sample κ (x,v) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [sample,projectV,Submodule.coe_smul,PiLp.smul_apply,smul_eq_mul,norm_smul,
    Real.norm_of_nonneg hr.le,mul_div_mul_left _ _ hr.ne']

theorem project_law (κ : ℝ) :
    MeasurePreserving (project (n := n) κ) (tilted κ n) (shellLaw κ n) := by

  refine ⟨project_meas κ,Measure.ext fun S hs => ?_⟩
  rw [Measure.map_apply (project_meas κ) hs,shellLaw,Measure.map_apply (sample_meas κ) hs,
    tilted,Measure.prod_apply (project_meas κ hs),Measure.prod_apply (sample_meas κ hs)]
  apply lintegral_congr
  intro x
  let C := (fun v : Hyper n => sample κ (x,v)) ⁻¹' S
  have hm : MeasurableSet C := measurable_prodMk_left (sample_meas κ hs)
  have hc : Conical C := by
    intro r hr v
    simp only [C,mem_preimage,scale_sample κ x hr]
  exact center_cone hc hm

lemma tilted_probability (hk : Small κ) (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (tilted κ n) := by

  haveI := positions_probability hk n
  unfold tilted
  infer_instance

lemma tilted_tail (hk : Small κ) (hn : 3 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    tilted κ n (Prod.fst ⁻¹' event n s) ≤ ENNReal.ofReal (128*exp (-s/8)) := by

  haveI := positions_probability hk n
  rw [tilted,←Measure.map_apply measurable_fst (event_meas n s),measurePreserving_fst.map_eq]
  exact positions_tail hk hn hs

lemma tilted_le (hk : Small κ) (hn : 3 ≤ n) {s : ℝ} {S : Set (Gas n)}
    (hm : MeasurableSet S) (hs : ∀ p ∈ S, stat p.1 ≤ s) :
    tilted κ n S ≤ ENNReal.ofReal (4*exp (s/100)) * product n S := by
  have hu := mass_lower hk hn
  have hl := (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<1/4)).trans_le hu
  rw [tilted,positionsLaw,Measure.prod_smul_left,Measure.smul_apply,smul_eq_mul,
    ENNReal.inv_mul_le_iff hl.ne' (mass_finite hk n)]
  refine le_trans ?_ (mul_le_mul_left hu _)
  rw [massPos,prod_withDensity_left (weight_meas κ),withDensity_apply _ hm,
    ←mul_assoc,← ENNReal.ofReal_mul (by norm_num),show (1:ℝ)/4*(4*exp (s/100)) = exp (s/100) by ring,
    product,← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem hm).mono fun p hp => weight_up hk hn _ (hs p hp))

/-- The constants in the rare-event comparison are independent of n.
First take n large at fixed s, then let s grow. -/
theorem transfer (hk : Small κ) (hn : 3 ≤ n) {S : Set (Gas n)}
    (hm : MeasurableSet S) {s : ℝ} (hs : 0 ≤ s) :
    tilted κ n S ≤ ENNReal.ofReal (128*exp (-s/8)) +
      ENNReal.ofReal (4*exp (s/100)) * product n S := by
  let B : Set (Gas n) := Prod.fst ⁻¹' event n s
  have hB : MeasurableSet B := measurable_fst (event_meas n s)
  have he : S ⊆ B ∪ (S \ B) := fun p hp => by
    by_cases h : p ∈ B
    · exact Or.inl h
    · exact Or.inr ⟨hp,h⟩
  refine ((measure_mono he).trans (measure_union_le _ _)).trans
    (add_le_add (tilted_tail hk hn hs) ?_)
  apply le_trans _ (mul_le_mul_right (measure_mono (diff_subset : S \ B ⊆ S)) _)
  apply tilted_le hk hn (hm.diff hB)
  intro p hp
  exact (not_le.mp (show ¬s ≤ stat p.1 from hp.2)).le

end Gases.RingGas.Maxwell
