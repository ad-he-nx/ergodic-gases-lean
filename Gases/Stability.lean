module

public import Gases.Interval
public import Gases.Square
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
/-! Quantitative estimates for Section 5. The hypotheses here measure the
size of the perturbation. No analytic approximation theorem is presumed. -/
noncomputable section
namespace Gases
open Real Set
variable {x y u v t : ℝ}

def weight (u v : ℝ) := (u-v)^4
def reference (u v t : ℝ) := 1/(f u v t + weight u v)

theorem reference_safe (ht : Param t) (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) :
    0 < f u v t + weight u v := by
  by_cases e : u = v
  · rw [e,f_diag, weight,sub_self,zero_pow (by decide : 4 ≠ 0),add_zero]
    exact d_pos _
  have hn : 0 ≤ f u v t := by linarith [(f_bounds hu hv ht).1,(prod_mem hu hv).1]
  exact add_pos_of_nonneg_of_pos hn (by unfold weight; have := sub_ne_zero.mpr e; positivity)

lemma extension_identity (hf : 0 < f u v t) :
    1/f u v t = reference u v t + weight u v * (1/(f u v t*(f u v t + weight u v))) := by
  have hw : 0 ≤ weight u v := by unfold weight; positivity
  have h := add_pos_of_pos_of_nonneg hf hw
  unfold reference
  field_simp

lemma B_cubic (ht : Param t) (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) :
    (u-v)^2/40 ≤ B u v t := by
  linarith [diff_bound hu hv,interaction_bound hu hv ht]

lemma denominator_bound (ht : Param t) (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) :
    f u v t ^ 2 * d u ^ 2 ≤ 64 := by
  have h₀ : 0 ≤ f u v t := by linarith [(f_bounds hu hv ht).1,(prod_mem hu hv).1]
  have h₁ : d u ≤ 2 := by unfold d; linarith [sq_le_one hu]
  calc
    _ ≤ 4^2 * 2^2 := mul_le_mul (pow_le_pow_left₀ h₀ (f_bounds hu hv ht).2 2)
      (pow_le_pow_left₀ (d_pos u).le h₁ 2) (sq_nonneg _) (by norm_num)
    _ = 64 := by norm_num

/-- Uniform cubic lower bound, including the upper parameter endpoint. -/
theorem cubic_margin (ht : Param t) (hx : 0 < x) (hxy : x < y) (hy : y < π) :
    sin x * (cos x - cos y)^3 / 2560 ≤ deriv (fun z => extV z y t) x := by
  have h₁ : x ∈ Ioo 0 π := ⟨hx,hxy.trans hy⟩
  have hc := sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hx.le hy.le hxy)
  have hs := sin_pos_of_mem_Ioo h₁
  have hp := f_pos (cos_mem x) (cos_mem y) ht (no_pole h₁ y)
  have hd := d_pos (cos x)
  rw [extV_force ht h₁,slopeV,le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (denominator_bound ht (cos_mem x) (cos_mem y))
    (show 0 ≤ sin x * (cos x - cos y)^3 / 2560 by positivity)
  have hb := mul_le_mul_of_nonneg_left (B_cubic ht (cos_mem x) (cos_mem y))
    (mul_pos hs hc).le
  linarith

lemma perturb_bound {e e' w s : ℝ} (hw : 0 < w) (hu : w ≤ 2) (hs : 0 < s)
    (he : |e| ≤ 1/20000) (he' : |e'| ≤ s/20000) :
    4*w^3*(-s)*e + w^4*e' < s*w^3/2560 := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp he).1 (show 0 ≤ 4*w^3*s by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp he').2 (show 0 ≤ w^4 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ s*w^3 by positivity)
  linarith [show 0 < s*w^3 by positivity]

theorem perturbed_interval (ht : Param t) (hx : 0 < x) (hxy : x < y) (hy : y < π)
    {e : ℝ → ℝ} (hd : DifferentiableAt ℝ e x)
    (he : |e x| ≤ 1/20000) (he' : |deriv e x| ≤ sin x/20000) :
    0 < deriv (fun z => extV z y t - weight (cos z) (cos y)*e z) x := by
  have h₁ : x ∈ Ioo 0 π := ⟨hx,hxy.trans hy⟩
  have hp := f_pos (cos_mem x) (cos_mem y) ht (no_pole h₁ y)
  have hc := sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hx.le hy.le hxy)
  have hw : cos x - cos y ≤ 2 := by linarith [cos_le_one x,neg_one_le_cos y]
  have bound := perturb_bound hc hw (sin_pos_of_mem_Ioo h₁) he he'
  have hu := cubic_margin ht hx hxy hy
  rw [extV_force ht h₁] at hu
  have dh := (((hasDerivAt_cos x).sub_const (cos y)).fun_pow 4).fun_mul hd.hasDerivAt
  have h := ((V_deriv hp.ne').sub dh).deriv
  unfold weight
  erw [h]
  norm_num
  linarith

lemma periodic_denominator (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (ht : Param t) :
    p x y t ≤ 6 := by
  have hg : 0 ≤ g x y := by unfold g; nlinarith [hx.1,hx.2,hy.1,hy.2]
  have hu : g x y ≤ 2 := by unfold g; nlinarith [hx.1,hx.2,hy.1,hy.2]
  have h₁ := mul_le_mul ht.2 (show 1-x ≤ 1 by linarith [hx.1])
    (sub_nonneg.mpr hx.2) (by norm_num)
  have h₂ := mul_le_mul h₁ (show 1-y ≤ 1 by linarith [hy.1])
    (sub_nonneg.mpr hy.2) (by norm_num)
  have h₃ := mul_le_mul h₂ (pow_le_pow_left₀ hg hu 3) (pow_nonneg hg 3) (by norm_num)
  unfold p
  linarith

theorem perturbed_square (ht : Param t) (y : ℝ) (hx : 0 < |x|) (hu : |x| < π/2)
    {e : ℝ → ℝ} (hd : DifferentiableAt ℝ e x)
    (he : |deriv e x| ≤ |sin (2*x)|/288) :
    0 < -x * deriv (fun z => extU z y t + e z) x := by
  have hc := cos_pos_of_mem_Ioo (abs_lt.mp hu)
  have hp := p_pos (cos2_mem x) (cos2_mem y) ht (.inl (sq_pos_of_pos hc))
  have hs := square_sin hx hu
  have hpb := periodic_denominator (cos2_mem x) (cos2_mem y) ht
  have hq := periodic_bound (cos2_mem x) (cos2_mem y) ht
  have hm := mul_le_mul_of_nonneg_left he hx.le
  rw [← mul_div_assoc, ← abs_mul x (sin (2*x)), abs_of_pos hs] at hm
  have hi : x*deriv e x ≤ x*sin (2*x)/288 := (le_abs_self _).trans (by rw [abs_mul]; exact hm)
  erw [((U_deriv hp.ne').add hd.hasDerivAt).deriv]
  rw [mul_add,← mul_div_assoc,← mul_assoc,neg_mul_neg]
  have pos : x * sin (2*x) / 144 ≤ x * sin (2*x) * px (cos x^2) (cos y^2) t /
      p (cos x^2) (cos y^2) t^2 := by
    rw [le_div_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hpb 2) hs.le
    have h₂ := mul_le_mul_of_nonneg_left hq hs.le
    linarith
  linarith

end Gases
