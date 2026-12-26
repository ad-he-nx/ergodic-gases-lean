module

public import Gases.New.WindingJacobian

@[expose] public section
/-! A planar lower bound on the Jacobian for a half-Lipschitz
correction. Testing on a column of the adjugate avoids all changes
between Euclidean and supremum norm. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Change
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

variable {U : Plane → Plane}
theorem linear_lower (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U)
    (x y : Plane) :
    ‖y‖ ≤ 2 * ‖fderiv ℝ (move U) x y‖ ∧
    ‖fderiv ℝ (move U) x y - y‖ ≤ ‖y‖/2 := by
  let A := fderiv ℝ U x
  have h : ‖A‖ ≤ 1/2 := by simpa [A] using! norm_fderiv_le_of_lipschitz ℝ (x₀:=x) l
  have q := (A.le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg y))
  have fr : fderiv ℝ (move U) x = ContinuousLinearMap.id ℝ Plane + A :=
    ((hasFDerivAt_id x).add ((s.differentiable (by simp) x).hasFDerivAt)).fderiv
  simp only [fr,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,add_sub_cancel_left]
  have z := norm_sub_le (y+A y) (A y)
  rw [add_sub_cancel_right] at z
  constructor <;> linarith

theorem jac_lower (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U) (x : Plane) :
    1/4 ≤ jac U x := by
  let A := fderiv ℝ (move U) x
  let a := A (1,0)
  let b := A (0,1)
  have bd : |b.2-1| ≤ 1/2 := by
    have H := (norm_snd_le (A (0,1) - (0,1))).trans (linear_lower s l x _).2
    simpa [b,A,Prod.norm_def] using! H
  let y := (b.2,-a.2)
  have vy : 1/2 ≤ ‖y‖ := by
    refine le_trans ?_ (norm_fst_le y)
    change 1/2 ≤ ‖b.2‖
    rw [Real.norm_eq_abs]
    exact (by linarith [(abs_le.mp bd).1] : 1/2 ≤ b.2).trans (le_abs_self _)
  have e : A y = (A.det,0) := by
    rw [show y = b.2 • (1,0) + (-a.2) • (0,1) by simp [y,Prod.mk_add_mk],
      map_add,map_smul,map_smul,determinant]
    change b.2 • a + (-a.2) • b = (a.1*b.2-b.1*a.2,0)
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have k : ‖A y‖ = jac U x := by rw [e]; simp [jac,A,Prod.norm_def]
  have h : ‖y‖ ≤ 2 * ‖A y‖ := (linear_lower s l x y).1
  linarith

end Gases.RingGas.Maxwell.Change
