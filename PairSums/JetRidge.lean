module

public import PairSums.JetDiff
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
namespace PairSums
open scoped ContDiff
variable {u v w p q : Plane} {F G : Plane → ℝ} {a b C : ℝ}


namespace RidgeJet

variable {f g h : ℝ → ℝ}

lemma orthogonal (v : Plane) : dot v (rot v) = 0 := by
  unfold dot rot
  dsimp
  ring

lemma deriv_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

lemma dir (hf : ContDiff ℝ ∞ f) (p u v : Plane) :
    DX v p (ridge u f) (deriv f (dot u p) * dot u v) :=
  (DX.linear v p u).comp (((contDiff_infty_iff_deriv.mp hf).1 (dot u p)).hasDerivAt)

/-- Differentiation perpendicular to the third ridge removes that summand. -/
lemma along_w (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (u v w : Plane) :
    D (rot w) (ridge u f + ridge v g + ridge w h) = fun p =>
      ridge u (deriv f) p * dot u (rot w) + ridge v (deriv g) p * dot v (rot w) := by
  funext p
  have H := ((dir hf p u (rot w)).add (dir hg p v (rot w))).add (dir hh p w (rot w))
  simpa only [ridge,orthogonal,mul_zero,add_zero] using! H.value

/-- Only the first ridge survives the two transverse derivatives. -/
lemma along_vw (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (u v w : Plane) :
    D (rot v) (D (rot w) (ridge u f + ridge v g + ridge w h)) = fun p =>
      ridge u (deriv (deriv f)) p * dot u (rot v) * dot u (rot w) := by
  rw [along_w hf hg hh]
  funext p
  have U := (dir (deriv_smooth hf) p u (rot v)).mul_const (dot u (rot w))
  have V := (dir (deriv_smooth hg) p v (rot v)).mul_const (dot v (rot w))
  simpa only [ridge,orthogonal,mul_zero,zero_mul,add_zero] using! (U.add V).value

end RidgeJet

end PairSums

