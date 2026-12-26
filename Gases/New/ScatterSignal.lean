module

public import Gases.New.ScatterLaw
public import Gases.New.RingHarmonics

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

lemma empirical_bound [NeZero n] [IsProbabilityMeasure μ] (hi : FirstMoment μ)
    (p : Gas n) {f : Particle → ℝ} (hf : Integrable f μ)
    (hl : ∀ x y, |f x - f y| ≤ cost x y) :
    |empirical f p - ∫ x, f x ∂μ| ≤ wasserstein μ p := by
  refine le_ciInf fun Q => ?_
  have hn := size_pos n
  have hb (i : Fin n) : |f (label p i) - ∫ y, f y ∂Q.row i| ≤
      ∫ y, cost (label p i) y ∂Q.row i := by
    have hc := integrable_const (μ := Q.row i) (f (label p i))
    have h := norm_integral_le_of_norm_le (f := fun y => f (label p i) - f y)
      (Q.integrable (cost_integrable hi (label p i)) i)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hl _ _)
    rwa [Real.norm_eq_abs,integral_sub hc (Q.integrable hf i),integral_const,probReal_univ,one_smul] at h
  have hu := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i)
  rw [Finset.sum_sub_distrib,Q.integral hf] at hu
  rw [empirical,Transport.price,avg,avg,div_sub' hn.ne',abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right hu hn.le

lemma wave_lip (θ : ℝ) (x y : Particle) : |wave 1 θ x.1 - wave 1 θ y.1| ≤ cost x y := by
  obtain ⟨r,hr,hd⟩ := optimal_difference x.1 y.1
  have he : x.1 = ((arg y.1+r:ℝ):Angle) := by
    rw [AddCircle.coe_add,arg_coe,hr,add_sub_cancel]
  rw [he,wave_eval _ _ _ (Or.inl rfl)]
  change |cos (1*(arg y.1+r)+θ) - cos (1*arg y.1+θ)| ≤ _
  apply (abs_cos_sub_cos_le _ _).trans
  rw [one_mul,one_mul,add_sub_add_right_eq_sub,add_sub_cancel_left,hd]
  exact le_add_of_nonneg_right dist_nonneg

lemma real_wave (p : Gas n) (θ : ℝ) :
    empirical (fun y => wave 1 θ y.1) p = observable p 1 θ := by
  rw [empirical,avg,observable,mode,div_eq_inv_mul,Nat.cast_one]
  rfl

lemma real_Z (p : Gas n) : empirical (fun y => wave 1 0 y.1) p = (Z p 1).re := by
  simp [real_wave,observable_re]

end Gases.RingGas.Scattering

