module

public import Gases.New.MaxwellBins

@[expose] public section
/-! Quadrature with an unbounded linearly growing test. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r : ℝ} {f : ℝ → ℝ}

private lemma quad_alg (hr : 10 ≤ r) {x y m : ℝ} (hm : 1-1/r^3 ≤ m)
    (hy : y ≤ 12)
    (h : (1-2/r^3)*(x + m*(6*r^2-10/r)) ≤ y + 6*r^2 + 1/r^2) :
    x-y ≤ 100/r := by
  have hh : 0 < r := by linarith
  have hl := cutoff_unit hr
  have hp : 0 < 1-2/r^3 := by linarith [show 2/r^3 = 2*(1/r^3) by ring]
  have hw : 1-3/r^3 ≤ (1-2/r^3)*m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hp.le)
    field_simp
    linarith
  have ha : 0 ≤ 6*r^2-10/r := by
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) hr 3]
  have hh' : (1-2/r^3)*x + (1-3/r^3)*(6*r^2-10/r) ≤ y+6*r^2+1/r^2 := by
    linarith [mul_le_mul_of_nonneg_right hw ha]
  rw [sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ hp
  have hk : y+6*r^2+1/r^2 - (1-3/r^3)*(6*r^2-10/r) ≤
      (1-2/r^3)*(100/r+y) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hy hh.le,
      mul_le_mul_of_nonneg_right hr (sq_nonneg r)]
  linarith

lemma quad_one (hr : 10 ≤ r) (hi : Integrable f normal)
    (hb : ∀ x, |f x| ≤ 10+2*|x|)
    (hl : ∀ j ∈ cells r, ∀ x ∈ bin r j, |f (vel r j) - f x| ≤ 10/r) :
    (∑ j ∈ cells r, wt r j * f (vel r j)) - (∫ x, f x ∂normal) ≤ 100/r := by
  have hh : 0 < r := by linarith
  have hu : (∫ x, f x ∂normal) ≤ 12 := by
    have H := integral_mono hi ((integrable_const 11).add normal_sq_integrable)
      (fun x => by
        simp only [Pi.add_apply]
        nlinarith [(abs_le.mp (hb x)).2,sq_nonneg (|x|-1),sq_abs x])
    simp only [Pi.add_apply,integral_add (integrable_const _) normal_sq_integrable,integral_const,probReal_univ,one_smul,normal_second] at H
    linarith
  let G (x : ℝ) := f x + 6*r^2 + 1/r^2*x^2
  have hg (x : ℝ) : 0 ≤ G x := by
    have H : 2*|x| ≤ r^2+1/r^2*x^2 := by
      field_simp
      nlinarith [sq_nonneg (r^2-|x|),sq_abs x]
    unfold G
    nlinarith [(abs_le.mp (hb x)).1]
  have hf (j : ℤ) (hj : j ∈ cells r) : 0 ≤ f (vel r j)+(6*r^2-10/r) := by
    have hx : 10/r ≤ 1 := div_le_one_of_le₀ hr hh.le
    nlinarith [(abs_le.mp (hb (vel r j))).1,(cell_iff hr _).mp hj]
  have he (j : ℤ) (hj : j ∈ cells r) (x : ℝ) (hx : x ∈ bin r j) :
      f (vel r j)+(6*r^2-10/r) ≤ G x := by
    unfold G
    linarith [(abs_le.mp (hl j hj x hx)).2,show 0 ≤ 1/r^2*x^2 by positivity]
  have hi₀ := integrable_const (μ := normal) (6*r^2)
  have hi₁ := normal_sq_integrable.const_mul (1/r^2)
  have h := bin_quad hr (show Integrable G normal from (hi.add hi₀).add hi₁) hg hf he
  unfold G at h
  simp_rw [mul_add (wt r _),Finset.sum_add_distrib,← Finset.sum_mul] at h
  rw [integral_add (show Integrable (fun x => f x + 6*r^2) normal from hi.add hi₀) hi₁,integral_add hi hi₀,integral_const,probReal_univ,one_smul,
    integral_const_mul,normal_second,mul_one] at h
  exact quad_alg hr (by linarith [(abs_le.mp (profile_zero hr)).1]) hu h

lemma quad_abs (hr : 10 ≤ r) (hi : Integrable f normal)
    (hb : ∀ x, |f x| ≤ 10+2*|x|)
    (hl : ∀ j ∈ cells r, ∀ x ∈ bin r j, |f (vel r j) - f x| ≤ 10/r) :
    |(∑ j ∈ cells r, wt r j * f (vel r j)) - (∫ x, f x ∂normal)| ≤ 100/r := by
  refine abs_le.mpr ⟨?_,quad_one hr hi hb hl⟩
  have hn := quad_one hr (f := fun x => -f x) hi.neg (by simpa using! hb)
    (by intro j hj x hx; simpa only [neg_sub_neg,abs_sub_comm] using! hl j hj x hx)
  simp_rw [mul_neg,Finset.sum_neg_distrib,integral_neg] at hn
  linarith
end Gases.RingGas.Maxwell
