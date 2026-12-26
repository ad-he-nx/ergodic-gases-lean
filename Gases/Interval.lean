module

public import Gases.Models

public import Gases.Derivatives
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! The wall field and the interaction on the original exterior chart. -/
noncomputable section
namespace Gases
open Real Set

def extV (x y t : ℝ) := -1/f (cos x) (cos y) t - W x - W y
def slopeV (x y t : ℝ) := sin x * (cos x - cos y) * B (cos x) (cos y) t /
  (f (cos x) (cos y) t ^2 * d (cos x)^2)

variable {x y t : ℝ}
lemma wall_deriv (x : ℝ) : HasDerivAt W (-sin x * (cos x / 3) / d (cos x)^2) x := by
  have hd : HasDerivAt (fun z => d (cos z)) (2*cos x*(-sin x)/3) x := by
    convert! (((hasDerivAt_cos x).fun_pow 2).div_const 3).const_add 1 using 1
    norm_num
  have hp := d_pos (cos x)
  convert! (hasDerivAt_const x (-1:ℝ)).fun_div (hd.const_mul 2)
    (mul_ne_zero (by norm_num) hp.ne') using 1
  field_simp
  ring

theorem wall_decreases : StrictAntiOn W (Icc 0 (π/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ => (wall_deriv x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro z hz
  have s := sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2,pi_pos])
  have c := cos_pos_of_mem_Ioo (x := z) ⟨by linarith [hz.1,pi_pos],hz.2⟩
  rw [(wall_deriv z).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr s) (by positivity))
    (sq_pos_of_pos (d_pos _))

theorem wall_increases : StrictMonoOn W (Icc (π/2) π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (wall_deriv x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro z hz
  have s := sin_pos_of_pos_of_lt_pi (by linarith [hz.1,pi_pos]) hz.2
  have c := cos_neg_of_pi_div_two_lt_of_lt hz.1 (by linarith [hz.2,pi_pos])
  rw [(wall_deriv z).deriv]
  exact div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr s)
    (div_neg_of_neg_of_pos c (by norm_num))) (sq_pos_of_pos (d_pos _))

theorem V_symmetric (x y t : ℝ) : extV x y t = extV y x t := by
  unfold extV; rw [f_comm]; ring

theorem V_diagonal (x t : ℝ) : extV x x t = 0 := by
  unfold extV W
  rw [f_diag]
  ring

lemma V_deriv (hf : f (cos x) (cos y) t ≠ 0) :
    HasDerivAt (fun z => extV z y t) (slopeV x y t) x := by
  have h := (df (cos x) (cos y) t).comp x (hasDerivAt_cos x)
  have he := (hasDerivAt_const x (-1:ℝ)).fun_div h hf
  convert! (he.sub (wall_deriv x)).sub_const (W y) using 1
  simp only [Function.comp_apply,slopeV]
  have hd := d_pos (cos x)
  field_simp
  linear_combination 3 * sin x * B_identity (cos x) (cos y) t

lemma no_pole (hx : x ∈ Ioo 0 π) (y : ℝ) : -1 < cos x * cos y := by
  have h₁ := cos_lt_cos_of_nonneg_of_le_pi hx.1.le le_rfl hx.2
  have h₂ := cos_lt_cos_of_nonneg_of_le_pi le_rfl hx.2.le hx.1
  rw [cos_pi] at h₁
  rw [cos_zero] at h₂
  have hc : cos x ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg (cos x + cos y), (cos2_mem y).2]

lemma extV_force (ht : Param t) (hx : x ∈ Ioo 0 π) (y : ℝ) :
    deriv (fun z => extV z y t) x = slopeV x y t :=
  (V_deriv (f_pos (cos_mem x) (cos_mem y) ht (no_pole hx y)).ne').deriv

lemma B_positive (ht : Param t) (h : cos x ≠ cos y) : 0 < B (cos x) (cos y) t := by
  have h₁ := diff_bound (cos_mem x) (cos_mem y)
  have h₂ := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  linarith [interaction_bound (cos_mem x) (cos_mem y) ht]

theorem interval_force (ht : Param t) (hx : 0 < x) (hxy : x < y) (hy : y < π) :
    0 < deriv (fun z => extV z y t) x ∧ deriv (fun z => extV x z t) y < 0 := by
  have h := cos_lt_cos_of_nonneg_of_le_pi hx.le hy.le hxy
  have h₁ : x ∈ Ioo 0 π := ⟨hx,hxy.trans hy⟩
  have h₂ : y ∈ Ioo 0 π := ⟨hx.trans hxy,hy⟩
  rw [show (fun z => extV x z t) = fun z => extV z x t from funext (fun z => V_symmetric _ _ _),
    extV_force ht h₁, extV_force ht h₂]
  have hp := f_pos (cos_mem x) (cos_mem y) ht (no_pole h₁ y)
  have hp' := f_pos (cos_mem y) (cos_mem x) ht (no_pole h₂ x)
  constructor
  · exact div_pos (mul_pos (mul_pos (sin_pos_of_mem_Ioo h₁) (sub_pos.mpr h))
      (B_positive ht h.ne')) (mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos (d_pos _)))
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sin_pos_of_mem_Ioo h₂) (sub_neg.mpr h)) (B_positive ht h.ne))
      (mul_pos (sq_pos_of_pos hp') (sq_pos_of_pos (d_pos _)))

theorem interval_reverse (ht : Param t) (hy : 0 < y) (hyx : y < x) (hx : x < π) :
    deriv (fun z => extV z y t) x < 0 ∧ 0 < deriv (fun z => extV x z t) y := by
  rw [show (fun z => extV z y t) = fun z => extV y z t from funext (fun z => V_symmetric _ _ _),
    show (fun z => extV x z t) = fun z => extV z x t from funext (fun z => V_symmetric _ _ _)]
  exact (interval_force ht hy hyx hx).symm

end Gases
