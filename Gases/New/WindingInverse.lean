module

public import Gases.New.MaxwellLaw
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
/-! A smooth correction with Lipschitz constant at most one half defines
a global smooth change of variables, with nonvanishing Jacobian. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Change
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

abbrev Plane := ℝ × ℝ
def move (U : Plane → Plane) (x : Plane) := x + U x

variable {U : Plane → Plane}

theorem lower (l : LipschitzWith (1/2) U) (x y : Plane) :
    dist x y ≤ 2 * dist (move U x) (move U y) := by
  have E : x-y = (move U x-move U y) - (U x-U y) := by unfold move; abel
  have t := norm_sub_le (move U x-move U y) (U x-U y)
  rw [←E] at t
  have k := l.dist_le_mul x y
  norm_num [dist_eq_norm] at k ⊢
  linarith

theorem onto (l : LipschitzWith (1/2) U) : Function.Surjective (move U) := by
  intro y
  let f (x : Plane) := y - U x
  have c : ContractingWith (1/2) f := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    have e : f x - f z = U z - U x := by unfold f; abel
    rw [dist_eq_norm,e,←dist_eq_norm,dist_comm (U z)]
    exact l.dist_le_mul _ _
  let a := ContractingWith.fixedPoint f c
  have e : y - U a = a := c.fixedPoint_isFixedPt
  exact ⟨a,(sub_eq_iff_eq_add.mp e).symm⟩

def homeo (l : LipschitzWith (1/2) U) : Plane ≃ₜ Plane := by
  have a : AntilipschitzWith 2 (move U) :=
    AntilipschitzWith.of_le_mul_dist fun x y => by simpa using! lower l x y
  let e := Equiv.ofBijective (move U) ⟨a.injective,onto l⟩
  have b : LipschitzWith 2 e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have q : dist (e.symm x) (e.symm y) ≤ 2 * dist (e (e.symm x)) (e (e.symm y)) :=
      lower l _ _
    simpa using! q
  exact ⟨e,continuous_id.add l.continuous,b.continuous⟩

theorem homeo_eq (l : LipschitzWith (1/2) U) : (homeo l : Plane → Plane) = move U := rfl

theorem smooth (s : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (move U) := contDiff_id.add s

theorem det_ne (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U) (x : Plane) :
    (fderiv ℝ (move U) x).det ≠ 0 := by
  let A := fderiv ℝ U x
  let D := ContinuousLinearMap.id ℝ Plane + A
  have fr : fderiv ℝ (move U) x = D :=
    ((hasFDerivAt_id x).add ((s.differentiable (by simp) x).hasFDerivAt)).fderiv
  rw [fr]
  change LinearMap.det D.toLinearMap ≠ 0
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not]
  apply LinearMap.ker_eq_bot'.mpr
  intro y e
  change y + A y = 0 at e
  have h : ‖A‖ ≤ 1/2 := by simpa [A] using! norm_fderiv_le_of_lipschitz ℝ (x₀:=x) l
  have q := (A.le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg y))
  have p : A y = -y := eq_neg_of_add_eq_zero_right e
  rw [p,norm_neg] at q
  exact norm_le_zero_iff.mp (by linarith)

theorem inverse_smooth (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U) :
    ContDiff ℝ ∞ (homeo l).symm := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  let x := (homeo l).symm y
  let A := (fderiv ℝ (move U) x).toContinuousLinearEquivOfDetNeZero (det_ne s l x)
  have D : HasFDerivAt (move U) (A : Plane →L[ℝ] Plane) x := by
    rw [show (A : Plane →L[ℝ] Plane) = fderiv ℝ (move U) x from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact ((smooth s).differentiable (by simp) x).hasFDerivAt
  exact (homeo l).toOpenPartialHomeomorph.contDiffAt_symm (a:=y) (f₀':=A)
    (mem_univ _) D (smooth s).contDiffAt

end Gases.RingGas.Maxwell.Change
