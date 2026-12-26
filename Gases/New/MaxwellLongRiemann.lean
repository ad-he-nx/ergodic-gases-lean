module

public import Gases.New.MaxwellLongBins

@[expose] public section
/-! Quadrature for Lipschitz tests growing linearly in velocity.
A moment bound at infinity keeps the cost O(1/q) even for q near R². -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (g : Scale) {f : ℝ → ℝ}

private lemma quad_alg {x y m : ℝ} (hm : 1-1/(g.q*g.R) ≤ m)
    (hy : y ≤ 12)
    (h : (1-2/(g.q*g.R))*(x + m*(6*g.R-10/g.q)) ≤ y + 6*g.R + 2/g.q) :
    x-y ≤ 100/g.q := by
  have hh := Rp g
  have hq := qp g
  have hl := tiny g
  have hp : 0 < 1-2/(g.q*g.R) := by
    linarith [show 2/(g.q*g.R) = 2*(1/(g.q*g.R)) by ring]
  have hw : 1-3/(g.q*g.R) ≤ (1-2/(g.q*g.R))*m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hp.le)
    field_simp
    linarith
  have ha : 0 ≤ 6*g.R-10/g.q := by
    linarith [div_le_one_of_le₀ (q10 g) hq.le,g.largeR]
  have hh' : (1-2/(g.q*g.R))*x + (1-3/(g.q*g.R))*(6*g.R-10/g.q) ≤
      y + 6*g.R + 2/g.q := by linarith [mul_le_mul_of_nonneg_right hw ha]
  rw [sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ hp
  have hk : y+6*g.R+2/g.q - (1-3/(g.q*g.R))*(6*g.R-10/g.q) ≤
      (1-2/(g.q*g.R))*(100/g.q+y) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right hy hq.le,
      mul_le_mul_of_nonneg_right g.largeR hq.le,g.largeq]
  linarith

lemma tail_help (x : ℝ) : 2*|x| ≤ 2*g.R + 2/g.R^9*‖x‖^10 := by
  have hh := Rp g
  rcases le_total |x| g.R with h|h
  · linarith [show 0 ≤ 2/g.R^9*‖x‖^10 by positivity]
  rw [norm_eq_abs]
  apply le_add_of_nonneg_of_le (by positivity)
  field_simp
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le h 9) (abs_nonneg x)
  linarith

lemma quad_one (hM : moment₁₀ ≤ g.R) (hi : Integrable f normal)
    (hb : ∀ x, |f x| ≤ 10+2*|x|)
    (hl : ∀ j ∈ cells g, ∀ x ∈ bin g j, |f (vel g j) - f x| ≤ 10/g.q) :
    (∑ j ∈ cells g, wt g j * f (vel g j)) - (∫ x, f x ∂normal) ≤ 100/g.q := by
  have hh := Rp g
  have hq := qp g
  have hu : (∫ x, f x ∂normal) ≤ 12 := by
    have H := integral_mono hi ((integrable_const 11).add normal_sq_integrable)
      (fun x => by
        simp only [Pi.add_apply]
        nlinarith [(abs_le.mp (hb x)).2,sq_nonneg (|x|-1),sq_abs x])
    simp only [Pi.add_apply,integral_add (integrable_const _) normal_sq_integrable,integral_const,
      probReal_univ,one_smul,normal_second] at H
    linarith
  let G (x : ℝ) := f x + 6*g.R + 2/g.R^9*‖x‖^10
  have hg (x : ℝ) : 0 ≤ G x := by
    unfold G
    linarith [(abs_le.mp (hb x)).1,tail_help g x,g.largeR]
  have hf (j : ℤ) (hj : j ∈ cells g) : 0 ≤ f (vel g j)+(6*g.R-10/g.q) := by
    have hx : 10/g.q ≤ 1 := div_le_one_of_le₀ (q10 g) hq.le
    linarith [(abs_le.mp (hb (vel g j))).1,(cell_iff g _).mp hj,g.largeR]
  have he (j : ℤ) (hj : j ∈ cells g) (x : ℝ) (hx : x ∈ bin g j) :
      f (vel g j)+(6*g.R-10/g.q) ≤ G x := by
    unfold G
    linarith [(abs_le.mp (hl j hj x hx)).2,show 0 ≤ 2/g.R^9*‖x‖^10 by positivity]
  have hi₀ := integrable_const (μ := normal) (6*g.R)
  have hi₁ := moment_i.const_mul (2/g.R^9)
  have h := bin_quad g (show Integrable G normal from (hi.add hi₀).add hi₁) hg hf he
  unfold G at h
  simp_rw [mul_add (wt g _),Finset.sum_add_distrib,← Finset.sum_mul] at h
  rw [integral_add (show Integrable (fun x => f x + 6*g.R) normal from hi.add hi₀) hi₁,
    integral_add hi hi₀,integral_const,probReal_univ,one_smul,integral_const_mul] at h
  have ht : 2/g.R^9*moment₁₀ ≤ 2/g.q := by
    apply (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 2/g.R^9)).trans
    field_simp
    linarith [g.upper,pow_le_pow_right₀ (R1 g) (by decide : 2 ≤ 8)]
  exact quad_alg g (by linarith [(abs_le.mp (profile_zero g)).1]) hu
    (h.trans (add_le_add le_rfl ht))


lemma quad_abs (hM : moment₁₀ ≤ g.R) (hi : Integrable f normal)
    (hb : ∀ x, |f x| ≤ 10+2*|x|)
    (hl : ∀ j ∈ cells g, ∀ x ∈ bin g j, |f (vel g j) - f x| ≤ 10/g.q) :
    |(∑ j ∈ cells g, wt g j * f (vel g j)) - (∫ x, f x ∂normal)| ≤ 100/g.q := by
  refine abs_le.mpr ⟨?_,quad_one g hM hi hb hl⟩
  have hn := quad_one g (f := fun x => -f x) hM hi.neg (by simpa using! hb)
    (by intro j hj x hx; simpa only [neg_sub_neg,abs_sub_comm] using! hl j hj x hx)
  simp_rw [mul_neg,Finset.sum_neg_distrib,integral_neg] at hn
  linarith

lemma response_lattice (F : Probe) (t : ℝ) {a : ℝ} (hM : moment₁₀ ≤ g.R)
    (ht : t ∈ Icc 0 (horizon g)) (ha : |a| ≤ 1) :
    |(∑ j ∈ cells g, wt g j * response F a t (vel g j)) - target F| ≤
      100/g.q + 136/(1+t) := by
  have hh := Rp g
  have hq := qp g
  apply (abs_sub_le _ (∫ v, response F a t v ∂normal) _).trans
  refine add_le_add (quad_abs g hM (response_i F t a) (fun x => response_bdd F t x ha) ?_)
    (response_mix F t ht.1 ha)
  intro j hj x hx
  apply (response_lip F t (vel g j) ha x).trans
  rw [abs_of_nonneg ht.1]
  apply le_trans (b := 2*((1+horizon g)*mesh g))
  · have := ht.1; have := large g; gcongr; exact ht.2; exact bin_err g hx
  unfold horizon mesh
  field_simp
  nlinarith [g.largeR]

end Gases.RingGas.Maxwell.Long
