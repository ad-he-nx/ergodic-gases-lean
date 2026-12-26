module

public import Gases.Models

public import Gases.New.ScatterLaw

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

def horizon (n : ℕ) := log (n : ℝ)/4

lemma radius_limit : Tendsto radius atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop

lemma radius_exp (n : ℕ) [NeZero n] : radius n = exp (-(log (n:ℝ))/8) := by
  rw [radius,rpow_def_of_pos (size_pos n)]
  congr 1
  ring

lemma horizon_exp (n : ℕ) [NeZero n] :
    (n:ℝ)^(-(1/4:ℝ)) = exp (-(horizon n)) := by
  rw [horizon,rpow_def_of_pos (size_pos n)]
  congr 1
  ring

lemma horizon_pos (n : ℕ) [NeZero n] : 0 ≤ horizon n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  exact div_nonneg (log_nonneg hn) (by norm_num)

lemma enough_time (κ ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      3*((n:ℝ)^(-(1/4:ℝ)) + 2*(κ*ε)*exp (-(horizon n))) * exp (horizon n/3) ≤ radius n := by
  have H : Tendsto (fun n : ℕ => exp (log (n:ℝ)/24)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num : (0:ℝ) < 24))
  filter_upwards [H.eventually (eventually_ge_atTop (3*(1+2*(κ*ε))))] with n hn
  intro inst
  rw [horizon_exp,radius_exp]
  calc
    _ = 3*(1+2*(κ*ε)) * exp (-(horizon n) + horizon n/3) := by rw [exp_add]; ring
    _ ≤ exp (log (n:ℝ)/24) * exp (-(horizon n) + horizon n/3) :=
      mul_le_mul_of_nonneg_right hn (exp_pos _).le
    _ = _ := by rw [←exp_add,horizon]; congr 1;ring
end Gases.RingGas.Scattering
