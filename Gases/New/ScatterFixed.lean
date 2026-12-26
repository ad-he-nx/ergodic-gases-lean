module

public import Gases.New.ScatterFree
public import Gases.New.ScatterResponse

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

structure Data (κ ε : ℝ) : Prop where
  small : Small κ
  pos : 0 < ε
  half : ε ≤ 1/2

namespace Data
variable (h : Data κ ε)
include h in
lemma unit : |ε| ≤ 1 := by rw [abs_of_pos h.pos]; linarith [h.half]

include h in
lemma bound (d : Corr) (z : ℝ × Particle) :
    ‖response (freeLaw ε 0) κ d z‖ ≤ 9/10*κ*ε + 1/10*‖d‖ := by
  haveI := freeLaw_prob h.unit 0
  have hl := response_lip (μ := freeLaw ε 0) h.small d 0 z
  have hf : |response (freeLaw ε 0) κ 0 z| ≤ 9/10*κ*ε := by
    unfold response
    rw [X_zero]
    exact free_field_bound h.pos h.half h.small _ _
  rw [dist_zero_right] at hl
  rw [Real.norm_eq_abs]
  linarith [(abs_sub_abs_le_abs_sub _ _).trans hl]

def F (d : Corr) : Corr :=
  haveI := freeLaw_prob h.unit 0
  .ofNormedAddCommGroup _ (response_cont (μ := freeLaw ε 0) κ d)
    _ (h.bound d)

lemma F_norm (d : Corr) : ‖h.F d‖ ≤ 9/10*κ*ε + 1/10*‖d‖ := by
  have hk := h.small.1
  have he := h.pos
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (h.bound d)

lemma contract : ContractingWith (1/10 : ℝ≥0) (fun d => R (R (h.F d))) := by
  haveI := freeLaw_prob h.unit 0
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun d e => ?_⟩
  apply (R_dist _ _).trans
  apply (R_dist _ _).trans
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro z
  rw [Real.dist_eq]
  push_cast
  exact response_lip h.small d e z

def d : Corr := h.contract.fixedPoint _

lemma eq : R (R (h.F h.d)) = h.d := h.contract.fixedPoint_isFixedPt

lemma d_norm : ‖h.d‖ ≤ κ*ε := by
  have hl := (R_norm (R (h.F h.d))).trans ((R_norm _).trans (h.F_norm h.d))
  rw [h.eq] at hl
  linarith

lemma force_norm : ‖h.F h.d‖ ≤ κ*ε := by linarith [h.F_norm h.d,h.d_norm]

end Data
end Gases.RingGas.Scattering

