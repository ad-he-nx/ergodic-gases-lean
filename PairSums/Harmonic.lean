module

public import PairSums.Cubic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PairSums
open Real Set
open scoped ContDiff
set_option maxHeartbeats 600000
variable {a C : ℝ} {u v w : Plane}

lemma stretch (x y : Plane) (r : ℝ) : dot x (r • y) = r*dot x y := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- No cancellation on a circle between a genuine cubic product
and a linear form. The radius and the linear form are arbitrary. -/
theorem harmonic {K : ℝ} (ha : 0 < a) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hK : K ≠ 0) (L : ℝ) :
    ∃ p : Plane, dot p p = a ∧
      K * (dot u p * dot v p * dot w p) +
      L * (dot u v * dot w p + dot v w * dot u p + dot w u * dot v p) ≠ 0 := by
  let r := √a
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  let A := L*(dot u v*w.1 + dot v w*u.1 + dot w u*v.1)/(K*r^2)
  let B := L*(dot u v*w.2 + dot v w*u.2 + dot w u*v.2)/(K*r^2)
  obtain ⟨z,hz,hf⟩ := cubic hu hv hw A B
  refine ⟨r • z,?_,?_⟩
  · have H : dot (r • z) (r • z) = r^2*dot z z := by
      simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [H,hz,mul_one,sq_sqrt ha.le]
  · simp only [stretch]
    have eq :
        L * (dot u v * (r*dot w z) + dot v w * (r*dot u z) + dot w u * (r*dot v z))
          = K*r^3*(A*z.1+B*z.2) := by
      unfold A B
      simp only [dot]
      field_simp
      ring
    rw [eq,show K*(r*dot u z*(r*dot v z)*(r*dot w z)) =
        K*r^3*(dot u z*dot v z*dot w z) by ring,← mul_add,← add_assoc]
    exact mul_ne_zero (mul_ne_zero hK (pow_ne_zero _ hr)) hf

end PairSums
