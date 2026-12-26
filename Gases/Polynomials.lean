module

public import Gases.Models

public import Gases.Tables
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Formulas (3) through (6) and their integer residuals. -/
noncomputable section
namespace Gases
open Certificate Certificate.Expr

lemma b_comm (u v : ℝ) : b u v = b v u := by unfold b; ring
lemma f_comm (u v t : ℝ) : f u v t = f v u t := by unfold f; rw [b_comm u v]; ring
lemma p_comm (x y t : ℝ) : p x y t = p y x t := by unfold p g; ring
lemma f_diag (u t : ℝ) : f u u t = d u := by unfold f b d; ring
lemma fu_diag (u t : ℝ) : fu u u t = u / 3 := by unfold fu bu; ring
lemma d_pos (u : ℝ) : 0 < d u := by unfold d; positivity

namespace Certificate.Expr
variable (x y t : ℝ) (e q : Expr)
@[simp] lemma val_add : value x y t (e+q) = value x y t e + value x y t q := rfl
@[simp] lemma val_mul : value x y t (e*q) = value x y t e * value x y t q := rfl
@[simp] lemma val_pow (n : ℕ) : value x y t (e^n) = value x y t e ^ n := rfl
@[simp] lemma val_neg : value x y t (-e) = -value x y t e := by
  change ((-1 : ℤ):ℝ) * value x y t e = _
  simp
@[simp] lemma val_sub : value x y t (e-q) = value x y t e - value x y t q := by
  change value x y t (e + (-q)) = _
  rw [val_add, val_neg, sub_eq_add_neg]
@[simp] lemma val_num (n : ℕ) : value x y t (no_index (OfNat.ofNat n : Expr)) = (n:ℝ) := by
  change ((n:ℤ):ℝ) = _
  simp
@[simp] lemma val_X : value x y t X = x := rfl
@[simp] lemma val_Y : value x y t Y = y := rfl
@[simp] lemma val_T : value x y t T = t := rfl
end Certificate.Expr

/-- An explicit polynomial on the whole square, including the diagonal. -/
def B (u v t : ℝ) := (value u v t Bcert/2239488 + (1-u*v))/20

lemma B_residual (u v t : ℝ) : value u v t Bcert = 2239488*(20*B u v t - (1-u*v)) := by
  unfold B; ring

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

lemma P_residual (x y t : ℝ) : value x y t Pcert = 108*(px x y t - 1/4) := by
  simp [Pcert, px, g]
  ring

lemma B_endpoint (t : ℝ) : B 1 1 t = 8*(27-64*t)/243 := by
  norm_num [B, Bcert, b0, b1, base6]
  ring

lemma B_identity (u v t : ℝ) :
    fu u v t * d u^2 - (u/3)*f u v t^2 = (v-u)*B u v t := by
  simp [B, Bcert, b0, b1, base6, f, fu, bu, d, b]
  ring

lemma K_residual (u v t : ℝ) : value u v t Kcert = 186624*(100*K u v t - (1+u*v)^2) := by
  simp [Kcert, q0, q1, q2, base6, K, Kpiece, f, fu, fuu, bu, b]
  ring

end Gases
