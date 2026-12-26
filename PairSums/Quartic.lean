module

public import PairSums.MassResult

@[expose] public section
/-! A quartic pair sum attaining the prescribed second-order radial
data for equal masses. -/
noncomputable section
namespace PairSums
open Real
open scoped ContDiff


def approx (C a : ℝ) (X : Plane) :=
  Real.exp (2*C+2) * (3 - 3 * (dot X X / a) + (dot X X / a)^2)

def poly (C a m z : ℝ) :=
  Real.exp (2*C+2)*(1 - (m/a)*z^2 + (2/9)*(m/a)^2*z^4)

theorem poly_smooth (C a m : ℝ) : ContDiff ℝ ∞ (poly C a m) := by
  unfold poly
  fun_prop

theorem approx_smooth (C a : ℝ) : ContDiff ℝ ∞ (approx C a) := by
  unfold approx dot
  fun_prop

theorem diff_fourth (x y z : ℝ) :
    (y-z)^4 + (z-x)^4 + (x-y)^4 =
      ((y-z)^2 + (z-x)^2 + (x-y)^2)^2 / 2 := by
  ring

variable {m : ℝ} {B : Plane →ₗ[ℝ] Triple}

theorem diff_second (hm : 0 < m) (hB : Frame m m m B) (X : Plane) :
    m * (((B X).2.1-(B X).2.2)^2 + ((B X).2.2-(B X).1)^2 +
      ((B X).1-(B X).2.1)^2) = 3 * dot X X := by
  have he : (B X).1+(B X).2.1+(B X).2.2 = 0 := by
    have hc := hB.zeroCenter X
    rw [center,←mul_add,←mul_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left hm.ne'
  rw [← hB.isometric,massDot]
  linear_combination -m*((B X).1+(B X).2.1+(B X).2.2)*he

theorem quartic (hm : 0 < m) (hB : Frame m m m B) (C a : ℝ) :
    pairFactor B 0 0 (poly C a m) (poly C a m) (poly C a m) = approx C a := by
  funext X
  let x := (B X).1
  let y := (B X).2.1
  let z := (B X).2.2
  let S := (y-z)^2 + (z-x)^2 + (x-y)^2
  have hs : m*S = 3*dot X X := diff_second hm hB X
  simp only [pairFactor,Prod.fst_zero,Prod.snd_zero,zero_add]
  change poly C a m (y-z) + poly C a m (z-x) + poly C a m (x-y) = _
  calc
    _ = exp (2*C+2) * (3 - (m/a)*S + (2/9)*(m/a)^2 *
        ((y-z)^4 + (z-x)^4 + (x-y)^4)) := by unfold poly S;ring
    _ = exp (2*C+2) * (3 - (m*S)/a + (m*S/a)^2/9) := by
      rw [diff_fourth]
      change exp (2*C+2) * (3 - (m/a)*S + (2/9)*(m/a)^2 * (S^2/2)) = _
      ring
    _ = _ := by rw [hs,approx];ring

end PairSums
