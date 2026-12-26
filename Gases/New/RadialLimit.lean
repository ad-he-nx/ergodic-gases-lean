module

public import Gases.New.RadialSlab

@[expose] public section
/-! Identification of the fixed-energy law as the one-sided derivative
of Liouville volume restricted to zero total momentum. The prefactor is
strictly positive and independent of the continuous test. -/
noncomputable section
namespace Gases.RingGas
open Set Real Filter Topology MeasureTheory Metric
open scoped ENNReal

variable {n : ℕ} {κ : ℝ} {f : Gas n → ℝ}

namespace Radial

lemma sample_eq (κ : ℝ) (x : Positions n) (v : Hyper n) :
    sample κ (x,v) = place (x,radial (kinetic κ x) v) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [sample,projectV,place,radial,kinetic,Submodule.coe_smul,PiLp.smul_apply,smul_eq_mul]
  ring

variable [NeZero n]

lemma mass_pos (hk : Small κ) (n : ℕ) [NeZero n] : 0 < (massPos κ n univ).toReal := by
  haveI := positions_probability hk n
  have hu : positionsLaw κ n univ = 1 := measure_univ
  rw [positionsLaw,Measure.smul_apply,smul_eq_mul] at hu
  rw [ENNReal.toReal_pos_iff]
  constructor
  · exact pos_of_ne_zero (fun h => by simp [h] at hu)
  exact lt_top_iff_ne_top.mpr (fun h => by simp [h] at hu)

lemma sample_integrable (hk : Small κ) (hf : Continuous f) :
    Integrable (fun p => f (sample κ p)) ((positionsLaw κ n).prod (diskLaw n)) := by
  haveI := positions_probability hk n
  obtain ⟨C,hC⟩ := (compact_box κ n).exists_bound_of_continuousOn
    (hf.comp place_cont).continuousOn
  refine (integrable_const C).mono' (hf.measurable.comp (sample_meas κ)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [sample_eq]
  apply hC
  refine ⟨trivial,closedBall_subset_closedBall ?_ (radial_mem (kinetic κ p.1) p.2)⟩
  exact sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (available_bound hk (lift p.1)).2
    (Nat.cast_nonneg n)).trans (le_add_of_nonneg_right (by norm_num)))

def densityTest (κ : ℝ) (f : Gas n → ℝ) (x : Positions n) :=
  slopeR n (kinetic κ x) * (unitVol n * ∫ v,
    test f x (radial (kinetic κ x) v) ∂diskLaw n)

def scale (κ : ℝ) (n : ℕ) := factor n * unitVol n * (massPos κ n univ).toReal

lemma scale_pos (hk : Small κ) (hn : 2 ≤ n) : 0 < scale κ n :=
  mul_pos (mul_pos (factor_pos hn) (unitVol_pos n)) (mass_pos hk n)

lemma density_integral (hk : Small κ) (hf : Continuous f) :
    (∫ x, densityTest κ f x ∂uniform n) = scale κ n * ∫ p, f p ∂shellLaw κ n := by
  haveI := positions_probability hk n
  have htop : ∀ᵐ x ∂uniform n, weight κ x < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [shellLaw, integral_map (sample_meas κ).aemeasurable hf.aestronglyMeasurable,
    integral_prod _ (sample_integrable hk hf),positionsLaw,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_inv,scale,mul_assoc (factor n * unitVol n),
    mul_inv_cancel_left₀ (mass_pos hk n).ne',massPos,
    integral_withDensity_eq_integral_toReal_smul (weight_meas κ) htop,← integral_const_mul]
  congr 1
  funext x
  simp only [densityTest,test,slope_factor hk,sample_eq,smul_eq_mul]
  ring

theorem limit (hk : Small κ) (hn : 2 ≤ n) (hf : Continuous f) :
    Tendsto (fun δ => (∫ p in slab κ n δ, f p ∂ambient n) / δ)
      (𝓝[>] (0:ℝ)) (𝓝 (scale κ n * ∫ p, f p ∂shellLaw κ n)) := by
  haveI := hyper_nontrivial hk hn
  obtain ⟨C,hC⟩ := sectionAverage_bound hk hf
  have D : Tendsto (fun δ => ∫ x, sectionAverage κ f δ x ∂uniform n)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, densityTest κ f x ∂uniform n)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun δ => (sectionAverage_meas κ δ hf).aestronglyMeasurable)
      ?_ (integrable_const C) (Eventually.of_forall fun x =>
        average_limit (test_cont hf x) (kinetic_pos hk x))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hd using Eventually.of_forall (hC δ hd)
  rw [density_integral hk hf] at D
  refine D.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hd using (slab_eq hk hf hd.2).symm

end Radial

theorem shell_limit [NeZero n] (hk : Small κ) (hn : 2 ≤ n) :
    ∃ c > (0:ℝ), ∀ f : Gas n → ℝ, Continuous f →
      Tendsto (fun δ => (∫ p in {p : Gas n | energy κ (sectionMap p) ∈
        Ico ((n:ℝ)/2) ((n:ℝ)/2 + δ)}, f p ∂ambient n) / δ)
      (𝓝[>] (0:ℝ)) (𝓝 (c * ∫ p, f p ∂shellLaw κ n)) :=
  ⟨Radial.scale κ n,Radial.scale_pos hk hn,fun _ hf => Radial.limit hk hn hf⟩

end Gases.RingGas
