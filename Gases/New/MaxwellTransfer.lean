module

public import Gases.New.MaxwellLaw
public import Gases.New.ConcentrationDamping
public import Gases.New.RingExcursions

@[expose] public section
/-! Probability comparison for arbitrary terminal events, and the
exponential upper estimate for coherent initial data under both laws. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

open Concentration
variable {κ ε : ℝ} {n : ℕ} [NeZero n]

lemma mass_upper (hk : Small κ) (hn : 3 ≤ n) :
    massPos κ n univ ≤ ENNReal.ofReal (exp ((n:ℝ)/100)) := by
  rw [massPos,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (lintegral_mono (fun x => weight_up hk hn x (stat_le x))).trans_eq ?_
  rw [lintegral_const,measure_univ,mul_one]

lemma tilted_ge (hk : Small κ) (hn : 3 ≤ n) {S : Set (Gas n)} (hm : MeasurableSet S) :
    ENNReal.ofReal (exp (-(n:ℝ))) * product n S ≤ tilted κ n S := by
  have hl := (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<1/4)).trans_le (mass_lower hk hn)
  have hf := mass_finite hk n
  rw [tilted,positionsLaw,Measure.prod_smul_left,Measure.smul_apply,smul_eq_mul,
    ← ENNReal.mul_le_mul_iff_right hl.ne' hf,← mul_assoc _ (_⁻¹),ENNReal.mul_inv_cancel hl.ne' hf,one_mul]
  apply le_trans (mul_le_mul_left (mass_upper hk hn) _)
  rw [massPos,prod_withDensity_left (weight_meas κ),withDensity_apply _ hm,
    ←mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,product,← setLIntegral_const]
  apply lintegral_mono
  intro p
  dsimp only
  rw [weight_eq hk]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (by linarith [(log_bounds hk hn p.1).1,stat_le p.1,size_pos n]))

theorem alignment_probability (hk : Small κ) (hn : 3 ≤ n) (he : 0 < ε)
    (μ : Measure (Gas n)) (hμ : μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ)) :
    μ {p | ε/4 ≤ (Z p 1).re} ≤ ENNReal.ofReal (128*exp (-(n:ℝ)*ε^2/128)) := by
  have hu : shellLaw κ n {p | ε/4 ≤ ‖Z p 1‖} ≤
      ENNReal.ofReal (128*exp (-(n:ℝ)*ε^2/128)) := by
    rw [show -(n:ℝ)*ε^2/128 = -(n:ℝ)*(ε/4)^2/8 by ring]
    refine le_trans (measure_mono ?_) (equilibrium_threshold hk hn (by positivity : 0 ≤ ε/4))
    intro p hp
    exact ⟨-(Z p 1).arg,Or.inl (by rw [observable_max]; exact le_trans hp (le_abs_self _))⟩
  rcases hμ with rfl|⟨γ,rfl⟩
  · exact (measure_mono (show {p : Gas n | ε/4 ≤ (Z p 1).re} ⊆ {p | ε/4 ≤ ‖Z p 1‖} from
      fun _ h => le_trans h ((le_abs_self _).trans (Complex.abs_re_le_norm _)))).trans hu
  have hm : MeasurableSet {p : Gas n | ε/4 ≤ (Z p 1).re} :=
    measurableSet_le measurable_const (Complex.continuous_re.comp (Z_cont 1)).measurable
  rw [conditioned,Measure.map_apply (tune_meas γ) hm]
  apply le_trans (measure_mono ?_) hu
  intro p hp
  have h : ε/4 ≤ ‖Z (tune γ p) 1‖ :=
    le_trans hp ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rwa [tune,Z_rotate] at h

end Gases.RingGas.Maxwell
