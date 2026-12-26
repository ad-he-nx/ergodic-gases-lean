module

public import Gases.Derivatives

@[expose] public section
/-! The minimum-image square in the exterior formula. -/
noncomputable section
namespace Gases
open Real Set

def extU (z w t : ℝ) := -1 / p (cos z ^ 2) (cos w ^ 2) t

theorem square_pullback (z w t : ℝ) : extU z w t = -1/f (cos (z+w)) (cos (z-w)) t := by
  rw [change_coordinates]; rfl

theorem square_symmetry (z w t : ℝ) :
    extU (z+π) w t = extU z w t ∧ extU z (w+π) t = extU z w t ∧
    extU (-z) w t = extU z w t ∧ extU z (-w) t = extU z w t ∧ extU w z t = extU z w t := by
  simp [extU,cos_add_pi,p_comm (cos w^2) (cos z^2)]

variable {z w t : ℝ}
lemma U_deriv (hp : p (cos z ^ 2) (cos w ^ 2) t ≠ 0) :
    HasDerivAt (fun r => extU r w t)
      (-sin (2*z) * px (cos z ^ 2) (cos w ^ 2) t / p (cos z ^ 2) (cos w ^ 2) t ^2) z := by
  have he := (dp (cos z ^ 2) (cos w ^ 2) t).comp z ((hasDerivAt_cos z).fun_pow 2)
  convert! (hasDerivAt_const z (-1:ℝ)).fun_div he hp using 1
  simp only [Function.comp_apply,sin_two_mul,Nat.cast_ofNat]
  ring

lemma square_sin (hz : 0 < |z|) (hz' : |z| < π/2) : 0 < z * sin (2*z) := by
  rcases abs_lt.mp hz' with ⟨hl,hr⟩
  rcases lt_or_gt_of_ne (abs_pos.mp hz) with h|h
  · exact mul_pos_of_neg_of_neg h (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
  · exact mul_pos h (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem square_force₁ (ht : Param t) (w : ℝ) (hz : 0 < |z|) (hz' : |z| < π/2) :
    0 < -z * deriv (fun r => extU r w t) z := by
  have hx := cos2_mem z
  have hy := cos2_mem w
  have hc := cos_pos_of_mem_Ioo (abs_lt.mp hz')
  have hp := p_pos hx hy ht (.inl (sq_pos_of_pos hc))
  have hd : 0 < px (cos z ^ 2) (cos w ^ 2) t :=
    lt_of_lt_of_le (by norm_num) (periodic_bound hx hy ht)
  rw [(U_deriv hp.ne').deriv, ← mul_div_assoc, ← mul_assoc,neg_mul_neg]
  exact div_pos (mul_pos (square_sin hz hz') hd) (sq_pos_of_pos hp)

theorem square_force₂ (ht : Param t) (z : ℝ) (hw : 0 < |w|) (hw' : |w| < π/2) :
    0 < -w * deriv (fun r => extU z r t) w := by
  rw [show (fun r => extU z r t) = fun r => extU r z t from
    funext (fun r => (square_symmetry r z t).2.2.2.2)]
  exact square_force₁ ht z hw hw'

/-- Reflection about any coordinate b forces a zero derivative there. -/
lemma at_reflection {F : ℝ → ℝ} {b : ℝ} (hd : DifferentiableAt ℝ F b)
    (hs : ∀ x, F (2*b-x) = F x) : deriv F b = 0 := by
  have he : HasDerivAt F (deriv F b) (2*b-b) := by
    rw [show 2*b-b = b by ring]
    exact hd.hasDerivAt
  have hh := he.comp b ((hasDerivAt_id' b).const_sub (2*b))
  rw [show F ∘ (fun x => 2*b-x) = F from funext hs] at hh
  linarith [hh.unique hd.hasDerivAt]

theorem square_zeros {F : ℝ → ℝ} (hd : Differentiable ℝ F)
    (he : ∀ x, F (-x) = F x) (hp : ∀ x, F (x+π) = F x) :
    deriv F 0 = 0 ∧ deriv F (π/2) = 0 ∧ deriv F (-(π/2)) = 0 := by
  refine ⟨at_reflection (hd _) ?_,at_reflection (hd _) ?_,at_reflection (hd _) ?_⟩
  · intro x; simpa using! he x
  · intro x
    rw [show 2*(π/2)-x = -x+π by ring, hp,he]
  · intro x
    rw [← hp (2 * -(π/2)-x), show 2 * -(π/2)-x+π = -x by ring,he]

theorem exterior_zeros (ht : Param t) (hw : cos w ≠ 0) :
    deriv (fun r => extU r w t) 0 = 0 ∧ deriv (fun r => extU r w t) (π/2) = 0 ∧
    deriv (fun r => extU r w t) (-(π/2)) = 0 := by
  apply square_zeros
  · intro z
    exact (U_deriv (p_pos (cos2_mem z) (cos2_mem w) ht (.inr (sq_pos_of_ne_zero hw))).ne').differentiableAt
  · exact fun z => (square_symmetry z w t).2.2.1
  · exact fun z => (square_symmetry z w t).1

end Gases
