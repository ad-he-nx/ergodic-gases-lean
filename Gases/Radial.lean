module

public import Gases.Splice

@[expose] public section
/-! Signs and curvature for the interpolated cap throughout r ≤ 2ρ. -/
noncomputable section
namespace Gases.Cap
open Real Set Filter Topology
open scoped ContDiff
variable {a s : ℝ}

lemma blend_deriv (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivAt (blend a)
      ((1-cut a s)*(-4*(1-s)/(1+s)^3) + cut a s*(a/6) +
        deriv (cut a) s * (a*s/6 - h s)) s := by
  have dc := ((cut_smooth ha).differentiable (by simp) s).hasDerivAt
  have dl := ((hasDerivAt_id' s).const_mul a).div_const 6
  convert! ((dc.const_sub 1).fun_mul (dh hs)).add (dc.fun_mul dl) using 1
  ring

lemma transition_order (ha : 0 < a) (ha' : a ≤ 1) (hs : 1 < s) (he : s ≤ 1+a/4) :
    h s < a*s/6 := by
  have hl : 0 ≤ (s-1)/(1+s) := div_nonneg (by linarith) (by linarith)
  have hu : (s-1)/(1+s) ≤ a/4 :=
    (div_le_iff₀ (by linarith : 0 < 1+s)).mpr (by nlinarith)
  have hq := pow_le_pow_left₀ hl hu 2
  rw [h,show 1-s = -(s-1) by ring,neg_div,neg_sq]
  nlinarith

lemma cut_contribution (ha : 0 < a) (ha' : a ≤ 1) (hs : 1 < s) :
    0 ≤ deriv (cut a) s * (a*s/6 - h s) := by
  rcases le_or_gt s (1+a/4) with he|he
  · exact mul_nonneg (cut_mono ha).deriv_nonneg (sub_nonneg.mpr (transition_order ha ha' hs he).le)
  · have H : cut a =ᶠ[𝓝 s] (fun _ => 1) := by
      filter_upwards [lt_mem_nhds he] with x hx using cut_r ha hx.le
    rw [((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq H).deriv,zero_mul]

lemma blend_increasing (ha : 0 < a) (ha' : a ≤ 1) (hs : 1 < s) :
    0 < deriv (blend a) s := by
  have hs₀ : 0 < s := by linarith
  have c₀ : 0 ≤ cut a s := smoothTransition.nonneg _
  have c₁ : cut a s ≤ 1 := smoothTransition.le_one _
  have h₁ : 0 < -4*(1-s)/(1+s)^3 :=
    div_pos (mul_pos_of_neg_of_neg (by norm_num) (by linarith)) (by positivity)
  rw [(blend_deriv ha hs₀.le).deriv]
  apply add_pos_of_pos_of_nonneg _ (cut_contribution ha ha' hs)
  rcases c₀.eq_or_lt with h₀ | h₀
  · rw [← h₀]; simpa using! h₁
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr c₁) h₁.le)
    (mul_pos h₀ (by positivity))

lemma blend_lt (ha : 0 < a) (ha' : a ≤ 1) (hs : 0 < s) (hr : s ≤ 4) :
    blend a s < 1 := by
  have c₀ : 0 ≤ cut a s := smoothTransition.nonneg _
  have c₁ : cut a s ≤ 1 := smoothTransition.le_one _
  have h₀ : a*s/6 < 1 := by nlinarith
  unfold blend
  rcases c₀.eq_or_lt with e|e
  · rw [← e]; simpa using! h_lt_one hs
  have H := mul_le_mul_of_nonneg_left (h_lt_one hs).le (sub_nonneg.mpr c₁)
  linarith [mul_lt_mul_of_pos_left h₀ e]

theorem inward_force (ha : 0 < a) (ha' : a ≤ 1) (hs : 0 ≤ s) (hr : s ≤ 4) :
    deriv (radial a) s < 0 := by
  rcases hs.eq_or_lt with e|e
  · rw [← e,(radial_deriv ha (by norm_num : (-1:ℝ) < 0)).deriv,
      slope_inner ha (by linarith : 0 ≤ 1 + a/8)]
    norm_num
  have h := blend_lt ha ha' e hr
  rw [← radial_identity ha e] at h
  by_contra! h'
  linarith [mul_nonneg (show 0 ≤ 2*s by positivity) h']

/-- In the dimensionless coordinate s the radial Laplacian is 2 h'(s)/a. -/
def radialK (a s : ℝ) := -2 * deriv (blend a) s / (a * exp (2 * radial a s))

theorem radialK_inside (ha : 0 < a) (hs : 0 ≤ s) (hr : s ≤ 1) :
    radialK a s = K a (radial a 0 - 2) s := by
  have he : blend a =ᶠ[𝓝 s] h := by
    filter_upwards [gt_mem_nhds (show s < 1+a/8 by linarith)] with z hz
    simp [blend,cut_l ha hz.le]
  unfold radialK
  rw [((dh hs).congr_of_eventuallyEq he).deriv,radial_inner ha hs (by linarith)]
  unfold K A
  field_simp
  ring

theorem radialK_outside (ha : 0 < a) (ha' : a ≤ 1) (hs : 1 < s) :
    radialK a s < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (blend_increasing ha ha' hs))
      (mul_pos ha (exp_pos _))

theorem cap_range (ha : 0 < a) (ha' : a ≤ 1) (hs : 0 ≤ s) :
    0 ≤ radialK a s ↔ s ≤ 1 := by
  constructor
  · exact fun h => le_of_not_gt (fun h₁ => (radialK_outside ha ha' h₁).not_ge h)
  intro h
  rw [radialK_inside ha hs h]
  rcases h.eq_or_lt with e|e
  · rw [e,K_one]
  · exact (K_pos ha _ hs e).le

end Gases.Cap
