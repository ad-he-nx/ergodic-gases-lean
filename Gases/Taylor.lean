module

public import Gases.Models

public import Gases.Polynomials
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Exact Taylor remainders on the dilated annulus. The remainders are
analytic at zero. This also keeps spatial derivatives under control. -/
noncomputable section
namespace Gases.Pole
open Real Set

theorem cosine_remainder : ∃ C : ℝ → ℝ, AnalyticAt ℝ C 0 ∧
    ∀ z, cos z = 1 - z^2/2 + z^4/24 + z^6*C z := by
  obtain ⟨C,hC,e⟩ := (show AnalyticAt ℝ cos 0 from analyticAt_cos).exists_eq_sum_add_pow_mul 6
  refine ⟨C,hC,fun z => ?_⟩
  rw [e]
  norm_num [Finset.sum_range_succ, Nat.factorial, smul_eq_mul, iteratedDeriv_succ',
    Real.deriv_cos',Real.deriv_sin]
  ring

theorem log_remainder : ∃ L : ℝ → ℝ, AnalyticAt ℝ L 0 ∧
    ∀ z, log (1+z) = z + z^2*L z := by
  have ha : AnalyticAt ℝ (fun z => log (1+z)) 0 :=
    (analyticAt_log (x := 1+(0:ℝ)) (by norm_num)).comp (analyticAt_const.add analyticAt_id)
  obtain ⟨L,hL,e⟩ := ha.exists_eq_sum_add_pow_mul 2
  have hd : HasDerivAt (fun z => log (1+z)) 1 0 := by
    convert! ((hasDerivAt_id' (0:ℝ)).const_add 1).log (by norm_num) using 1
    norm_num
  refine ⟨L,hL,fun z => ?_⟩
  simpa [Finset.sum_range_succ,smul_eq_mul,iteratedDeriv_one,hd.deriv] using! e z

def q (C : ℝ → ℝ) (e x : ℝ) := -x^4/24 - e^2*x^6*C (e*x)
def w (C : ℝ → ℝ) (e x : ℝ) := x^2/2 + e^2*q C e x
def bil (u v : ℝ) := -(u^2+4*u*v+v^2)/6
def base (C : ℝ → ℝ) (e x y : ℝ) :=
  w C e x + w C e y + e^2*bil (w C e x) (w C e y)
def remB (C : ℝ → ℝ) (e x y : ℝ) :=
  -x^6*C (e*x) - y^6*C (e*y) -
  ((w C e x+x^2/2)*q C e x + 4*(w C e x*q C e y + q C e x*(y^2/2)) +
    (w C e y+y^2/2)*q C e y)/6
def remF (C : ℝ → ℝ) (t e x y : ℝ) :=
  remB C e x y + t/4 * (2-e^2*(w C e x+w C e y))^2 * base C e x y ^3
def remU (C : ℝ → ℝ) (t e x y : ℝ) :=
  -r2 x y/6 + e^2*(2*remF C t e x y / r2 x y)
def remPhi (C L : ℝ → ℝ) (t e x y : ℝ) :=
  -1/2 * (2*remF C t e x y / r2 x y + remU C t e x y ^2 * L (e^2*remU C t e x y))

variable {C L : ℝ → ℝ}
def CosExp (C : ℝ → ℝ) := ∀ z, cos z = 1 - z^2/2 + z^4/24 + z^6*C z
def LogExp (L : ℝ → ℝ) := ∀ z, log (1+z) = z + z^2*L z

lemma cos_eq (hc : CosExp C) (e x : ℝ) : cos (e*x) = 1 - e^2*w C e x := by
  rw [hc]; unfold w q; ring

lemma b_scaled (hc : CosExp C) (e x y : ℝ) :
    b (cos (e*x)) (-cos (e*y)) = e^2*base C e x y := by
  rw [cos_eq hc,cos_eq hc]; unfold b base bil; ring

lemma base_expansion (C : ℝ → ℝ) (e x y : ℝ) :
    base C e x y = r2 x y/2 - e^2*(r2 x y)^2/12 + e^4*remB C e x y := by
  unfold base r2 remB w q bil; ring

theorem denominator_expansion (hc : CosExp C) (t e x y : ℝ) :
    f (cos (e*x)) (-cos (e*y)) t =
      e^2*r2 x y/2 - e^4*(r2 x y)^2/12 + e^6*remF C t e x y := by
  unfold f remF
  rw [b_scaled hc,cos_eq hc,cos_eq hc]
  nth_rw 1 [base_expansion]
  ring

lemma factorization (hc : CosExp C) (t e x y : ℝ) (hr : 0 < r2 x y) :
    f (cos (e*x)) (-cos (e*y)) t = (e^2*r2 x y/2)*(1+e^2*remU C t e x y) := by
  rw [denominator_expansion hc]
  unfold remU
  field_simp
  ring

theorem log_expansion (hc : CosExp C) (hl : LogExp L) (t e x y : ℝ) (he : e ≠ 0)
    (hr : 0 < r2 x y) (hf : 0 < f (cos (e*x)) (-cos (e*y)) t) :
    -1/2*log (f (cos (e*x)) (-cos (e*y)) t) =
      -1/2*log (e^2*r2 x y/2) + e^2*r2 x y/12 + e^4*remPhi C L t e x y := by
  rw [factorization hc t e x y hr] at hf ⊢
  have hn := right_ne_zero_of_mul hf.ne'
  rw [Real.log_mul (by positivity) hn,hl]
  unfold remPhi
  generalize L (e^2*remU C t e x y) = z
  unfold remU
  ring

end Gases.Pole
