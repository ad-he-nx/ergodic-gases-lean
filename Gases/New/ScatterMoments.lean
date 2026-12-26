module

public import Gases.New.ScatterDecay
public import Gases.New.ScatterLine

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

lemma angular_lip (k θ : ℝ) (hk : k=1 ∨ k=2) (x y : Angle) :
    |wave k θ x - wave k θ y| ≤ k * dist x y := by
  obtain ⟨r,hr,hd⟩ := optimal_difference x y
  have he : x = ((arg y+r:ℝ):Angle) := by
    rw [AddCircle.coe_add,arg_coe,hr,add_sub_cancel]
  rw [he,wave_eval _ _ _ hk]
  change |cos (k*(arg y+r)+θ) - cos (k*arg y+θ)| ≤ _
  apply (abs_cos_sub_cos_le _ _).trans
  rw [add_sub_add_right_eq_sub,←mul_sub,add_sub_cancel_left,abs_mul,hd,
    abs_of_nonneg (show 0 ≤ k by rcases hk with rfl|rfl <;> norm_num),←he]

lemma angular_cont (k θ : ℝ) (hk : k=1 ∨ k=2) : Continuous (wave k θ) := by
  have hn : 0 ≤ k := by rcases hk with rfl|rfl <;> norm_num
  apply (LipschitzWith.of_dist_le_mul (K := ⟨k,hn⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq]
  exact angular_lip k θ hk x y

namespace Data
variable (h : Data κ ε)

def momentWave (k θ t : ℝ) := ∫ p, wave k θ p.1 ∂h.law t

lemma momentWave_eq (k θ t : ℝ) :
    h.momentWave k θ t = ∫ y, wave k θ (X h.d t y) ∂freeLaw ε 0 := by
  rw [momentWave,law,integral_map (f:=fun p => wave k θ p.1) (h.profile_space t).measurable.aemeasurable
    ((wave_meas _ _).comp measurable_fst).aestronglyMeasurable]
  rfl

lemma momentWave_cont (k θ : ℝ) (hk : k=1 ∨ k=2) : Continuous (h.momentWave k θ) := by
  haveI := freeLaw_prob h.unit 0
  rw [funext (h.momentWave_eq k θ)]
  refine continuous_of_dominated (F := fun t y => wave k θ (X h.d t y))
    (fun t => ((angular_cont k θ hk).comp (X_space h.d t)).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => ?_) (integrable_const 1)
    (ae_of_all _ fun p => (angular_cont k θ hk).comp (X_time h.d p))
  rw [Real.norm_eq_abs]
  exact abs_cos_le_one _
lemma second_wave (θ t : ℝ) :
    |h.momentWave 2 θ t| ≤ 2*(κ*ε)*exp (-t) := by
  haveI := freeLaw_prob h.unit 0
  haveI := freeLaw_prob h.unit t
  have hc : Continuous (fun p : Particle => wave 2 θ p.1) :=
    (angular_cont 2 θ (Or.inr rfl)).comp continuous_fst
  have hi : Integrable (fun p => wave 2 θ (X h.d t p)) (freeLaw ε 0) :=
    (integrable_const 1).mono'
      ((angular_cont 2 θ (Or.inr rfl)).comp (X_space h.d t)).aestronglyMeasurable
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hj : Integrable (fun p => wave 2 θ (shear t p).1) (freeLaw ε 0) :=
    (integrable_const 1).mono' (hc.comp (shear_cont t)).aestronglyMeasurable
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have eq := freeLaw_harmonic h.unit t 2 θ (Or.inr rfl)
  rw [freeLaw_shift,integral_map (shear_cont t).measurable.aemeasurable
    hc.aestronglyMeasurable,if_neg (by norm_num)] at eq
  have hh := integral_sub hi hj
  rw [eq,sub_zero] at hh
  rw [h.momentWave_eq,←hh]
  apply abs_avg_le
  intro p
  apply (angular_lip 2 θ (Or.inr rfl) _ _).trans
  have hu := X_bound h.d 0 t p
  rw [dist_zero_right,X_zero] at hu
  linarith [hu.trans (mul_le_mul_of_nonneg_left h.d_norm (exp_pos _).le)]

end Data
end Gases.RingGas.Scattering

