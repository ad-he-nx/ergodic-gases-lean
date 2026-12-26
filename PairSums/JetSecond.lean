module

public import PairSums.JetScalar
public import PairSums.JetRidge

@[expose] public section
noncomputable section
namespace PairSums
open scoped ContDiff
variable {u v w p q : Plane} {F G : Plane → ℝ} {a b C : ℝ}


namespace Profile

def radius (a : ℝ) (p : Plane) := dot p p * a⁻¹
def slope (a : ℝ) (u p : Plane) := dot u p * (2/a)

lemma radius_nonneg (ha : 0 < a) (p : Plane) : 0 ≤ radius a p := by
  apply mul_nonneg _ (inv_nonneg.mpr ha.le)
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma on_circle (ha : 0 < a) (hp : dot p p = a) : radius a p = 1 := by
  rw [radius,hp,mul_inv_cancel₀ ha.ne']

lemma radius_diff (a : ℝ) (p u : Plane) :
    DX u p (radius a) (slope a u p) :=
  ((DX.square u p).mul_const a⁻¹).change_val (by unfold slope; ring)

lemma slope_diff (a : ℝ) (p u v : Plane) :
    DX u p (slope a v) (slope a v u) := (DX.linear u p v).mul_const (2/a)

lemma cap_as_profile (C a : ℝ) : cap C a = fun p => f C (radius a p) := by
  funext p
  simp only [cap,f,t,radius,div_eq_mul_inv]

lemma cap_first (ha : 0 < a) (C : ℝ) (w : Plane) :
    D w (cap C a) = fun p => f1 C (radius a p) * slope a w p := by
  rw [cap_as_profile]
  funext p
  exact ((radius_diff a p w).comp (f_diff (radius_nonneg ha p) C)).value

lemma cap_second (ha : 0 < a) (C : ℝ) (v w : Plane) :
    D v (D w (cap C a)) = fun p =>
      f2 C (radius a p) * slope a v p * slope a w p + f1 C (radius a p) * slope a w v := by
  rw [cap_first ha]
  funext p
  have H := (radius_diff a p v).comp (f1_diff (radius_nonneg ha p) C)
  exact (H.mul (slope_diff a p v w)).value

lemma symmetric (v w : Plane) : dot w v = dot v w := by unfold dot;ring

end Profile

open Profile in
theorem second (ha : 0 < a) (hp : dot p p = a) (C : ℝ) (v w : Plane) :
    D v (D w (cap C a)) p =
      (8 * Real.exp (2*C+2) / a^2) * (dot v p * dot w p) -
      (2 * Real.exp (2*C+2) / a) * dot v w := by
  simp only [cap_second ha,on_circle ha hp,f2_at_one,f1_at_one,Profile.slope]
  rw [Profile.symmetric v w]
  ring

theorem ridge_second {f g h : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (p q u v w : Plane) (he : dot u p = dot u q) :
    D (rot v) (D (rot w) (ridge u f + ridge v g + ridge w h)) p =
    D (rot v) (D (rot w) (ridge u f + ridge v g + ridge w h)) q := by
  rw [RidgeJet.along_vw hf hg hh]
  simp only [ridge,he]

end PairSums

