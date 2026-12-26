module

public import PairSums.JetSecond

@[expose] public section
noncomputable section
namespace PairSums
open scoped ContDiff
variable {u v w p q : Plane} {F G : Plane → ℝ} {a b C : ℝ}


open Profile in
/-- A round cap gives a cubic term with a nonzero coefficient, plus a linear form. -/
theorem third (ha : 0 < a) (hp : dot p p = a) (C : ℝ) (u v w : Plane) :
    jet (cap C a) p u v w =
      (-44 * Real.exp (2*C+2) / a^3) * (dot u p * dot v p * dot w p) +
      (8 * Real.exp (2*C+2) / a^2) *
        (dot u v * dot w p + dot v w * dot u p + dot w u * dot v p) := by
  have H := radius_diff a p u
  have L := ((H.comp (f2_diff (radius_nonneg ha p) C)).mul (slope_diff a p u v)).mul
    (slope_diff a p u w)
  have R := (H.comp (f1_diff (radius_nonneg ha p) C)).mul_const (Profile.slope a w v)
  rw [jet,cap_second ha]
  refine (L.add R).value.trans ?_
  simp only [on_circle ha hp,f2_at_one,f3_at_one,Profile.slope,
    Profile.symmetric u v,Profile.symmetric v w]
  ring

open RidgeJet in
/-- Each of the three smooth ridges is annihilated by one transverse derivative. -/
theorem ridge_zero {f g h : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (p u v w : Plane) :
    jet (ridge u f + ridge v g + ridge w h) p (rot u) (rot v) (rot w) = 0 := by
  rw [jet,along_vw hf hg hh]
  have H := dir (deriv_smooth (deriv_smooth hf)) p u (rot u)
  have A := (H.mul_const (dot u (rot v))).mul_const (dot u (rot w))
  simpa only [orthogonal,mul_zero,zero_mul] using! A.value

end PairSums

