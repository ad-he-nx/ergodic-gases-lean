module

public import Gases.New.WindingInverse
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
/-! The absolute Jacobian, and commutation of the smooth change of
variables and its inverse with every deck translation. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Change
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

variable {U : Plane → Plane}
def period : Plane := (2*π,0)

def jac (U : Plane → Plane) (x : Plane) := |(fderiv ℝ (move U) x).det|

lemma determinant (A : Plane →L[ℝ] Plane) :
    A.det = (A (1,0)).1 * (A (0,1)).2 - (A (0,1)).1 * (A (1,0)).2 := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr]

lemma jac_pos (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U) (x : Plane) :
    0 < jac U x := abs_pos.mpr (det_ne s l x)

lemma jac_smooth (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U) :
    ContDiff ℝ ∞ (jac U) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ (move U)) := (smooth s).fderiv_right (by simp)
  have f (v : Plane) : ContDiff ℝ ∞ (fun x => fderiv ℝ (move U) x v) :=
    h.clm_apply contDiff_const
  have d : ContDiff ℝ ∞ (fun x => (fderiv ℝ (move U) x).det) := by
    simp_rw [determinant]
    exact ((f _).fst.mul (f _).snd).sub ((f _).fst.mul (f _).snd)
  simpa only [Real.norm_eq_abs] using! d.norm ℝ (det_ne s l)

lemma move_add (p : Function.Periodic U period) (x : Plane) (k : ℤ) :
    move U (x+k • period) = move U x+k • period := by
  simp only [move,p.zsmul k x]
  abel

lemma inverse_add (l : LipschitzWith (1/2) U) (p : Function.Periodic U period)
    (x : Plane) (k : ℤ) :
    (homeo l).symm (x+k • period) = (homeo l).symm x+k • period := by
  apply (homeo l).injective
  rw [Homeomorph.apply_symm_apply]
  exact ((move_add p _ k).trans (congrArg (· + k • period)
    ((homeo l).apply_symm_apply x))).symm

lemma jac_add (s : ContDiff ℝ ∞ U) (p : Function.Periodic U period)
    (x : Plane) (k : ℤ) : jac U (x+k • period) = jac U x := by
  let c := k • period
  have t := ((smooth s).differentiable (by simp) (x+c)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const c)
  have e : (move U ∘ fun z => id z + c) = fun z => move U z + c :=
    funext fun _ => move_add p _ k
  have w := t.fderiv
  rw [e,fderiv_add_const,ContinuousLinearMap.comp_id] at w
  unfold jac
  rw [←w]

end Gases.RingGas.Maxwell.Change
