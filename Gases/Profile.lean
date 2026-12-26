module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! The radial cap (8). The variable a is the squared coordinate radius ρ².
The independent variable s is the squared distance to the center divided by a. -/
noncomputable section
namespace Gases.Cap
open Real Set

def phi (C s : ℝ) := C + 2/(1+s)
def A (C s : ℝ) := exp (2 * phi C s)
def h (s : ℝ) := ((1-s)/(1+s))^2
def K (a C s : ℝ) := 8*(1-s)/(a*A C s*(1+s)^3)
def slopeK (a C s : ℝ) := 16*s*(s-3)/(a*A C s*(1+s)^5)

variable {a C s : ℝ}
lemma Apos (C s : ℝ) : 0 < A C s := exp_pos _
lemma dphi (C : ℝ) (hs : 0 ≤ s) : HasDerivAt (phi C) (-2/(1+s)^2) s := by
  have hx := hasDerivAt_id' s
  convert! ((hasDerivAt_const s (2:ℝ)).fun_div (hx.const_add 1)
    (by change 1 + s ≠ 0; positivity)).const_add C using 1
  ring

lemma dA (C : ℝ) (hs : 0 ≤ s) : HasDerivAt (A C) (-4*A C s/(1+s)^2) s := by
  convert! ((dphi C hs).const_mul 2).exp using 1
  unfold A; ring

lemma dh (hs : 0 ≤ s) : HasDerivAt h (-4*(1-s)/(1+s)^3) s := by
  have hx := hasDerivAt_id' s
  convert! (((hx.const_sub 1).fun_div (hx.const_add 1)
    (by change 1 + s ≠ 0; positivity)).fun_pow 2) using 1
  norm_num
  field_simp
  ring

lemma dK (ha : 0 < a) (C : ℝ) (hs : 0 ≤ s) : HasDerivAt (K a C) (slopeK a C s) s := by
  have hx := hasDerivAt_id' s
  have hp := Apos C s
  have hd := ((dA C hs).const_mul a).fun_mul ((hx.const_add 1).fun_pow 3)
  convert! ((hx.const_sub 1).const_mul 8).fun_div hd
    (by change a * A C s * (1+s)^3 ≠ 0; positivity) using 1
  unfold slopeK
  norm_num
  field_simp
  ring

lemma h_pos (h₁ : s < 1) (hs : 0 ≤ s) : 0 < h s :=
  sq_pos_of_pos (div_pos (sub_pos.mpr h₁) (by linarith))

lemma h_lt_one (hs : 0 < s) : h s < 1 := by
  unfold h
  rw [div_pow, div_lt_iff₀ (by positivity)]
  nlinarith

@[simp] lemma h_one : h 1 = 0 := by norm_num [h]
@[simp] lemma K_one (a C : ℝ) : K a C 1 = 0 := by simp [K]

lemma K_pos (ha : 0 < a) (C : ℝ) (hs : 0 ≤ s) (h₁ : s < 1) : 0 < K a C s := by
  have := Apos C s
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr h₁)) (by positivity)

lemma K_neg (ha : 0 < a) (C : ℝ) (h₁ : 1 < s) : K a C s < 0 := by
  have := Apos C s
  have : 0 < s := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr h₁)) (by positivity)

lemma K_slope_neg (ha : 0 < a) (C : ℝ) (hs : 0 < s) (h₁ : s ≤ 1) :
    slopeK a C s < 0 := by
  have := Apos C s
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)

theorem nondegenerate (ha : 0 < a) (C : ℝ) : deriv (K a C) 1 < 0 := by
  rw [(dK ha C zero_le_one).deriv]
  exact K_slope_neg ha C zero_lt_one le_rfl

theorem monotone_cap (ha : 0 < a) (C : ℝ) : StrictAntiOn (K a C) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun s hs => (dK ha C hs.1).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro s hs
  rw [(dK ha C hs.1.le).deriv]
  exact K_slope_neg ha C hs.1 hs.2.le

theorem radial_profile (ha : 0 < a) (C r : ℝ) :
    1 + r * deriv (fun u => phi C (u^2/a)) r = h (r^2/a) := by
  have hs : 0 ≤ r^2/a := by positivity
  have he := (dphi C hs).comp r (((hasDerivAt_id' r).fun_pow 2).div_const a)
  rw [show deriv (fun u => phi C (u^2/a)) r = _ from he.deriv]
  unfold h
  norm_num
  have hh : 0 < 1 + r^2/a := by positivity
  field_simp
  ring

theorem curvature_formula (ha : 0 < a) (C r : ℝ) (hr : 0 < r) :
    -(deriv (fun u => h (u^2/a)) r / r) / A C (r^2/a) = K a C (r^2/a) := by
  have hs : 0 ≤ r^2/a := by positivity
  have he := (dh hs).comp r (((hasDerivAt_id' r).fun_pow 2).div_const a)
  rw [show deriv (fun u => h (u^2/a)) r = _ from he.deriv]
  have := Apos C (r^2/a)
  unfold K
  norm_num
  field_simp
  ring

end Gases.Cap
