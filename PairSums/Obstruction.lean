module

public import PairSums.Harmonic
public import PairSums.Reflection
public import PairSums.JetResult
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PairSums
open Real Set
open scoped ContDiff
set_option maxHeartbeats 600000
variable {a C : ℝ} {u v w : Plane}

def Matches3 (A : Plane → ℝ) (C a : ℝ) : Prop :=
  ∀ p : Plane, dot p p = a → ∀ u v w, jet A p u v w = jet (cap C a) p u v w

def Matches2 (A : Plane → ℝ) (C a : ℝ) : Prop :=
  ∀ p : Plane, dot p p = a → ∀ v w, D v (D w A) p = D v (D w (cap C a)) p

variable {f g h : ℝ → ℝ}

/-- Equality of the third derivatives alone is impossible, even for
arbitrary nonzero covectors and no global conditions on the profiles. -/
theorem ridge_obstruction (ha : 0 < a) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ¬ Matches3 (ridge u f + ridge v g + ridge w h) C a := by
  intro H
  obtain ⟨p,hp,hn⟩ := harmonic ha (rot_ne hu) (rot_ne hv) (rot_ne hw)
    (K := -44 * Real.exp (2*C+2) / a^3)
    (div_ne_zero (mul_ne_zero (by norm_num) (Real.exp_pos _).ne') (pow_ne_zero _ ha.ne'))
    (8*Real.exp (2*C+2)/a^2)
  have he := H p hp (rot u) (rot v) (rot w)
  rw [ridge_zero hf hg hh,third ha hp] at he
  exact hn he.symm

theorem second_dot (ha : 0 < a) (hs : u + v + w = 0)
    (huv : dot u v < 0) (hvw : dot v w < 0) (hwu : dot w u < 0)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (H : Matches2 (ridge u f + ridge v g + ridge w h) C a) :
    dot w u = dot u v := by
  apply reflected_test ha hs huv hvw hwu
  intro p q hp hq he
  have E := ridge_second hf hg hh p q u v w he
  rw [H p hp,H q hq,second ha hp,second ha hq] at E
  exact mul_left_cancel₀ (by positivity : 8*Real.exp (2*C+2)/a^2 ≠ 0) (sub_left_inj.mp E)

end PairSums
