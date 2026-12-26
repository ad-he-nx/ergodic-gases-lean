module

public import Gases.Models

public import Mathlib.Tactic.LinearCombination
public import Gases.Bounds
public import Gases.Jacobi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Derivatives in Lemma 2 and the conformal curvature on the exterior. -/
noncomputable section
namespace Gases
open Set Real

lemma db (u v : ℝ) : HasDerivAt (fun z => b z v) (bu u v) u := by
  have h := hasDerivAt_id' u
  convert! ((h.mul_const v).const_add 1).sub (((h.add_const v).fun_pow 2).div_const 6) using 1
  unfold bu
  norm_num
  ring

lemma df (u v t : ℝ) : HasDerivAt (fun z => f z v t) (fu u v t) u := by
  have h := (hasDerivAt_id' u).sub_const v
  have D := db u v
  convert! D.add (((h.fun_pow 2).const_mul (t/4)).fun_mul (D.fun_pow 3)) using 1
  unfold fu
  norm_num
  ring

lemma dfu (u v t : ℝ) : HasDerivAt (fun z => fu z v t) (fuu u v t) u := by
  have h := (hasDerivAt_id' u).sub_const v
  have D := db u v
  have du : HasDerivAt (fun z => bu z v) (-1/3) u :=
    ((hasDerivAt_id' u).const_sub (2*v)).div_const 3
  have part := (h.const_mul 2).fun_mul (D.fun_pow 3)
  have rest := ((((h.fun_pow 2).mul_const 3).fun_mul (D.fun_pow 2)).fun_mul du)
  convert! du.add ((part.add rest).const_mul (t/4)) using 1
  unfold fuu
  simp only [Nat.cast_ofNat]
  ring

lemma dp (x y t : ℝ) : HasDerivAt (fun z => p z y t) (px x y t) x := by
  have h := hasDerivAt_id' x
  have D : HasDerivAt (fun z => g z y) (1-2*y/3) x := by
    convert! (h.add_const y).sub (((h.const_mul 2).mul_const y).div_const 3) using 1
    ring
  convert! D.add ((((h.const_sub 1).const_mul t).mul_const (1-y)).fun_mul (D.fun_pow 3)) using 1
  unfold px
  norm_num
  ring

lemma dp₂ (x y t : ℝ) : HasDerivAt (fun z => p x z t) (px y x t) y := by
  rw [show (fun z => p x z t) = fun z => p z x t from funext (fun z => p_comm x z t)]
  exact dp y x t

theorem lemma_two {u v t x y : ℝ} (ht : Param t)
    (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    f u u t = d u ∧ deriv (fun z => f z u t) u = u/3 ∧
    (1+u*v)^2/100 ≤ K u v t ∧
    deriv (fun z => f z v t) u * d u^2 - (u/3)*f u v t^2 = (v-u)*B u v t ∧
    (1-u*v)/20 ≤ B u v t ∧
    1/4 ≤ deriv (fun z => p z y t) x ∧ 1/4 ≤ deriv (fun z => p x z t) y := by
  rw [(df u u t).deriv, (df u v t).deriv, (dp x y t).deriv, (dp₂ x y t).deriv]
  exact ⟨f_diag u t,fu_diag u t,curvature_bound hu hv ht,B_identity u v t,
    interaction_bound hu hv ht,periodic_bound hx hy ht,periodic_bound hy hx ht⟩

lemma pmoves {x y t : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (ht : Param t) :
    p 0 y t < p x y t := by
  apply BG.incr hx.1 (fun z _ => dp z y t)
  intro z hz
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4)
    (periodic_bound ⟨hz.1.le,hz.2.le.trans hx.2⟩ hy ht)

lemma p_pos {x y t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (ht : Param t)
    (hn : 0 < x ∨ 0 < y) : 0 < p x y t := by
  have h0 : p 0 0 t = 0 := by norm_num [p,g]
  have zero : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rcases hx.1.eq_or_lt with he|hl
  · rw [← he,p_comm]
    exact h0.symm.trans_lt (pmoves ⟨hn.resolve_left (not_lt.mpr he.ge),hy.2⟩ zero ht)
  · apply lt_of_le_of_lt _ (pmoves ⟨hl,hx.2⟩ hy ht)
    rw [p_comm]
    rcases hy.1.eq_or_lt with he|hl'
    · rw [← he,h0]
    · exact (h0.symm.trans_lt (pmoves ⟨hl',hy.2⟩ zero ht)).le

lemma cos_mem (x : ℝ) : cos x ∈ Icc (-1:ℝ) 1 := ⟨neg_one_le_cos x,cos_le_one x⟩
lemma cos2_mem (x : ℝ) : cos x ^ 2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,sq_le_one (cos_mem x)⟩

theorem change_coordinates (z w t : ℝ) :
    f (cos (z+w)) (cos (z-w)) t = p (cos z ^ 2) (cos w ^ 2) t := by
  have h₁ : cos (z+w) * cos (z-w) = cos z ^ 2 + cos w ^ 2 - 1 := by
    rw [cos_add, cos_sub, show ∀ a b : ℝ, (a-b)*(a+b) = a^2-b^2 by intros; ring,
      mul_pow, mul_pow, sin_sq, sin_sq]
    ring
  have h₂ : (cos (z+w) + cos (z-w))^2 = 4*cos z^2*cos w^2 := by rw [cos_add,cos_sub]; ring
  have h₃ : (cos (z+w) - cos (z-w))^2 = 4*(1-cos z^2)*(1-cos w^2) := by
    rw [cos_add, cos_sub, show ∀ a b : ℝ, (a-b-(a+b))^2 = 4*b^2 by intros; ring,
      mul_pow, sin_sq, sin_sq]
    ring
  have E : b (cos (z+w)) (cos (z-w)) = g (cos z^2) (cos w^2) := by
    unfold b g
    rw [h₁,h₂]; ring
  unfold f p
  rw [E,h₃]
  ring

def extSlope (x y t : ℝ) := sin x * fu (cos x) (cos y) t / (2*f (cos x) (cos y) t)

lemma extPhi_deriv {x y t : ℝ} (hn : f (cos x) (cos y) t ≠ 0) :
    HasDerivAt (fun z => extPhi z y t) (extSlope x y t) x := by
  have D := (df (cos x) (cos y) t).comp x (hasDerivAt_cos x)
  convert! (D.log hn).const_mul (-1/2) using 1
  simp only [extSlope, Function.comp_apply]
  ring

lemma extPhi_second {x y t : ℝ} (hn : f (cos x) (cos y) t ≠ 0) :
    deriv (deriv (fun z => extPhi z y t)) x =
      Kpiece (cos x) (cos y) t / (2*f (cos x) (cos y) t^2) := by
  have D := (df (cos x) (cos y) t).comp x (hasDerivAt_cos x)
  have F := (dfu (cos x) (cos y) t).comp x (hasDerivAt_cos x)
  have E : HasDerivAt (fun z => extSlope z y t)
      (Kpiece (cos x) (cos y) t / (2*f (cos x) (cos y) t^2)) x := by
    convert! ((hasDerivAt_sin x).fun_mul F).fun_div (D.const_mul 2)
      (mul_ne_zero (by norm_num) hn) using 1
    simp only [Function.comp_apply, Kpiece]
    field_simp
    linear_combination -(fu (cos x) (cos y) t ^2 -
      f (cos x) (cos y) t * fuu (cos x) (cos y) t) * (sin_sq_add_cos_sq x)
  apply HasDerivAt.deriv
  apply E.congr_of_eventuallyEq
  filter_upwards [D.continuousAt.eventually_ne hn] with z hz
  exact (extPhi_deriv (x := z) (y := y) (t := t) hz).deriv

theorem exterior_curvature {x y t : ℝ} (ht : Param t) (hn : -1 < cos x * cos y) :
    gaussian (fun u v => extPhi u v t) x y < 0 := by
  have hf := f_pos (cos_mem x) (cos_mem y) ht hn
  have he : (fun z => extPhi x z t) = fun z => extPhi z x t := by
    funext z; unfold extPhi; rw [f_comm]
  have hK : 0 < K (cos x) (cos y) t := lt_of_lt_of_le
    (div_pos (sq_pos_of_pos (by linarith)) (by norm_num)) (curvature_bound (cos_mem x) (cos_mem y) ht)
  apply mul_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos _))
  unfold lap
  rw [he, extPhi_second hf.ne',extPhi_second (x := y) (y := x) (t := t)
    (by rw [f_comm]; exact hf.ne'), f_comm (cos y) (cos x), ← add_div]
  exact div_pos hK (by positivity)
end Gases
