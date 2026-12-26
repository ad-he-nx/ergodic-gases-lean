module

public import PairSums.JetBase
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PairSums
open Real Set
open scoped ContDiff
set_option maxHeartbeats 600000
variable {a C : ℝ} {u v w : Plane}

/-- The order-three Fourier coefficients, up to convention and scale. -/
def real3 (u v w : Plane) :=
  u.1*v.1*w.1 - u.1*v.2*w.2 - u.2*v.1*w.2 - u.2*v.2*w.1

def imag3 (u v w : Plane) :=
  u.1*v.1*w.2 + u.1*v.2*w.1 + u.2*v.1*w.1 - u.2*v.2*w.2

lemma amplitude (u v w : Plane) :
    (real3 u v w)^2 + (imag3 u v w)^2 = dot u u * dot v v * dot w w := by
  unfold real3 imag3 dot
  ring

lemma dot_pos (hu : u ≠ 0) : 0 < dot u u := by
  by_contra! h
  apply hu
  unfold dot at h
  exact Prod.ext (by change u.1 = 0; nlinarith [sq_nonneg u.2])
    (by change u.2 = 0; nlinarith [sq_nonneg u.1])

lemma rot_ne (hu : u ≠ 0) : rot u ≠ 0 := by
  intro eq
  apply hu
  simpa [rot,Prod.ext_iff,and_comm] using! eq

/-- Four points of the unit circle detect the third harmonic of a product
of three real linear forms, independently of any added first harmonic. -/
theorem cubic (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (A B : ℝ) :
    ∃ z : Plane, dot z z = 1 ∧ dot u z * dot v z * dot w z + A*z.1+B*z.2 ≠ 0 := by
  by_contra! H
  have x := H (1,0) (by norm_num [dot])
  have y := H (0,1) (by norm_num [dot])
  have p := H (3/5,4/5) (by norm_num [dot])
  have q := H (3/5,-4/5) (by norm_num [dot])
  simp only [dot] at x y p q
  have re : real3 u v w = 0 := by
    unfold real3
    linear_combination 25/16 * x - 125/96 * p - 125/96 * q
  have im : imag3 u v w = 0 := by
    unfold imag3
    linear_combination 125/72 * p - 125/72 * q - 25/9 * y
  have pos := mul_pos (mul_pos (dot_pos hu) (dot_pos hv)) (dot_pos hw)
  rw [← amplitude,re,im] at pos
  norm_num at pos

end PairSums
