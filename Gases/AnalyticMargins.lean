module

public import Gases.AnalyticSlope

@[expose] public section
/-! Uniform force margins on the modified disks and their complement.
They include the approach to the endpoints and the minimum-image ties. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole Filter Topology
open scoped ContDiff
set_option maxHeartbeats 600000
variable {P : ℝ → ℝ → ℝ} {e x y z w t m : ℝ}

lemma lower_periodic {F : ℝ → ℝ → ℝ}
    (cts : Continuous (fun p : Point => F p.1 p.2)) (hpos : ∀ x y, 0 < F x y)
    (period : ∀ x y, F (x+2*π) y = F x y) (sw : ∀ x y, F x y = F y x) :
    ∃ c > (0:ℝ), ∀ x y, c ≤ F x y := by
  let T := 2*π
  have pos : 0 < T := by unfold T; positivity
  have hc : IsCompact (Icc 0 T) := isCompact_Icc
  have hn := nonempty_Icc.mpr pos.le
  obtain ⟨p,_,hp⟩ := (hc.prod hc).exists_isMinOn (hn.prod hn) cts.continuousOn
  refine ⟨F p.1 p.2,hpos p.1 p.2,?_⟩
  intro x y
  have reduce (u : ℝ) : ∃ n : ℤ, u - n • T ∈ Icc 0 T := by
    obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico pos u 0
    rw [zero_add] at hi
    exact ⟨i,Ico_subset_Icc_self hi⟩
  obtain ⟨i,hi⟩ := reduce x
  obtain ⟨j,hj⟩ := reduce y
  have per (u : ℝ) : Function.Periodic (fun a => F a u) T :=
    fun a => period a u
  have eq (u v : ℝ) (n : ℤ) : F (u-n • T) v = F u v := (per v).sub_zsmul_eq (x := u) n
  have h : F p.1 p.2 ≤ F (x-i • T) (y-j • T) :=
    hp (show (x-i • T,y-j • T) ∈ (Icc 0 T) ×ˢ (Icc 0 T) from ⟨hi,hj⟩)
  rwa [eq,sw x (y-j • T),eq,sw y x] at h

lemma lower_factor (d : Data P t e) : ∃ c > (0:ℝ), ∀ x y, c ≤ A P t e x y :=
  lower_periodic (A_smooth d).continuous (A_pos P t e) (periodic P t e) (swap d)

lemma wall_margin (d : Data P t e) (hx : 0 < x) (hxy : x < y) (hy : y < π)
    (h : cos x * cos y < 0 ∧ radius e x y ≤ 4) :
    sin x * (cos x - cos y)^3 / 2560 ≤ deriv (fun z => V P t e z y) x := by
  have hl := cos_lt_cos_of_nonneg_of_le_pi hx.le hy.le hxy
  have hp : 0 < cos x := by
    rcases mul_neg_iff.mp h.1 with h|h
    · exact h.1
    exact h.2.trans hl
  have hm : x < π/2 := by
    by_contra! h'
    have hc := cos_le_cos_of_nonneg_of_le_pi (by positivity) (hxy.trans hy).le h'
    rw [cos_pi_div_two] at hc
    exact hp.not_ge hc
  have hs := sin_pos_of_pos_of_lt_pi hx (hxy.trans hy)
  have he := d.scale.1
  have co := coord_direct e (x := x) ⟨by linarith [pi_pos],hm⟩
  have hv := (inside_near d h.1 h.2).comp_tendsto
    (show Tendsto (fun z => (z,y)) (𝓝 x) (𝓝 (x,y)) from
      (continuous_id.prodMk continuous_const).continuousAt)
  have eq : (fun z => metricLog P t e z y) =ᶠ[𝓝 x]
      (fun z => P (e⁻¹*z) (localCoord e y)) := by
    filter_upwards [hv,co] with z hz hc
    exact hz.trans (congrArg (fun u => P u (localCoord e y)) hc)
  have hpos : 0 < localCoord e x := co.eq_of_nhds.symm ▸ (mul_pos (inv_pos.mpr he) hx)
  have hd := neg_of_mul_neg_right (d.cap.direct _ _ hpos.ne' h.2) hpos.le
  rw [co.eq_of_nhds] at hd
  have hneg : deriv (fun z => metricLog P t e z y) x < 0 := by
    rw [eq.deriv_eq,deriv_comp_mul_left e⁻¹ (fun z => P z (localCoord e y)),smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr he) hd
  have dh := ((((differentiableAt_of_deriv_ne_zero hneg.ne).hasDerivAt.const_mul 2).exp.neg).sub
    (wall_deriv x)).sub_const (W y)
  have hx3 : x ≤ π/3 := by
    have H := h.2
    unfold radius r2 at H
    have h₁ : localCoord e x ≤ 2 := by nlinarith [sq_nonneg (localCoord e y)]
    rw [co.eq_of_nhds,← div_eq_inv_mul] at h₁
    linarith [(div_le_iff₀ he).mp h₁,d.scale.2,pi_pos]
  have hc : 1/2 ≤ cos x := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith [pi_pos]) hx3
  have d1 : Gases.d (cos x) ≤ 2 := by unfold Gases.d; linarith [(cos2_mem x).2]
  have h0 := d_pos (cos x)
  have dw : -sin x * (cos x / 3) / Gases.d (cos x)^2 ≤ -sin x / 24 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 := pow_le_pow_left₀ h0.le d1 2
    linarith [mul_le_mul_of_nonneg_left h2 hs.le,mul_le_mul_of_nonneg_left hc hs.le]
  have hv3 := pow_le_pow_left₀ (sub_pos.mpr hl).le
    (show cos x-cos y ≤ 2 by linarith [cos_le_one x,neg_one_le_cos y]) 3
  have ha := neg_pos.mpr (mul_neg_of_pos_of_neg (exp_pos (2*metricLog P t e x y))
    (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2) hneg))
  unfold V A
  erw [dh.deriv]
  linarith [mul_le_mul_of_nonneg_left hv3 hs.le]

theorem interval_margin (d : Data P t e) (hx : 0 < x) (hxy : x < y) (hy : y < π) :
    sin x * (cos x - cos y)^3 / 2560 ≤ deriv (fun z => V P t e z y) x := by
  by_cases h : cos x*cos y < 0 ∧ radius e x y ≤ 4
  · exact wall_margin d hx hxy hy h
  have hv := (outside_A_near d h).comp_tendsto
    (show Tendsto (fun z => (z,y)) (𝓝 x) (𝓝 (x,y)) from
      (continuous_id.prodMk continuous_const).continuousAt)
  have eq : (fun z => V P t e z y) =ᶠ[𝓝 x] fun z => extV z y t := by
    filter_upwards [hv] with z hz
    change A P t e z y = 1/f (cos z) (cos y) t at hz
    rw [V,extV,hz,neg_div]
  rw [eq.deriv_eq]
  exact cubic_margin d.param hx hxy hy

lemma square_margin_cap (d : Data P t e) (hm : 0 < m) (md : TieMargin P m)
    (hz : z ∈ Ioo (0:ℝ) (π/2)) (hw : w ∈ Icc (0:ℝ) (π/2))
    (h : cos (z+w)*cos (z-w) < 0 ∧ radius e (z+w) (z-w) ≤ 4) :
    A P t e (z+w) (z-w) * (e⁻¹*(m*e⁻¹)) * sin (2*z) ≤
      -deriv (fun u => U P t e u w) z := by
  have hb : z-w ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [hz.1,hw.2],by linarith [hz.2,hw.1]⟩
  have neg := neg_of_mul_neg_left h.1 (cos_pos_of_mem_Ioo hb).le
  have ha : z+w ∈ Ioo (π/2) π := by
    refine ⟨?_,by linarith [hz.2,hw.2]⟩
    by_contra! hle
    exact neg.not_ge (cos_nonneg_of_mem_Icc ⟨by linarith [hz.1,hw.1,pi_pos],hle⟩)
  have he := d.scale.1
  have hp : 0 < tied e z := mul_pos (inv_pos.mpr he) (sub_pos.mpr hz.2)
  have hr : 2*r2 (tied e z) (tied e w) ≤ 4 := by
    have H := h.2
    rw [radius,(fold_square e ha hb).1,(fold_square e ha hb).2] at H
    unfold r2 at H ⊢
    linarith
  let f := fun u => P (u+tied e w) (u-tied e w)
  have df : deriv f (tied e z) ≤ -(m*tied e z) := md _ _ hp hr
  let g := fun u => metricLog P t e (u+w) (u-w)
  have heq : g =ᶠ[𝓝 z] fun u => f (e⁻¹*(π/2-u)) := by
    have hv := (inside_near d h.1 h.2).comp_tendsto
      (show Tendsto (fun u => (u+w,u-w)) (𝓝 z) (𝓝 (z+w,z-w)) from
        ((continuous_id.add continuous_const).prodMk (continuous_id.sub continuous_const)).continuousAt)
    have h₁ : ∀ᶠ u in 𝓝 z, u+w ∈ Ioo (π/2) π :=
      (continuous_id.add continuous_const).continuousAt.eventually (Ioo_mem_nhds ha.1 ha.2)
    have h₂ : ∀ᶠ u in 𝓝 z, u-w ∈ Ioo (-(π/2)) (π/2) :=
      (continuous_id.sub continuous_const).continuousAt.eventually (Ioo_mem_nhds hb.1 hb.2)
    filter_upwards [hv,h₁,h₂] with u hu hu₁ hu₂
    change g u = P (localCoord e (u+w)) (localCoord e (u-w)) at hu
    rw [hu,(fold_square e hu₁ hu₂).1,(fold_square e hu₁ hu₂).2,cap_even₂ d]
    rfl
  have dp : e⁻¹*(m*tied e z) ≤ deriv g z := by
    rw [heq.deriv_eq,deriv_comp_const_sub (fun u => f (e⁻¹*u)),deriv_comp_mul_left,smul_eq_mul]
    unfold tied at df ⊢
    linarith only [mul_le_mul_of_nonneg_left df (inv_pos.mpr he).le]
  have HD := (((differentiableAt_of_deriv_ne_zero (lt_of_lt_of_le (by positivity) dp).ne').hasDerivAt.const_mul 2).exp).neg
  have sinB : sin (2*z) ≤ π-2*z := by
    rw [← sin_pi_sub (2*z)]
    exact sin_le (by linarith [hz.2])
  have H : e⁻¹*(m*e⁻¹)*sin (2*z) ≤ 2*deriv g z := by
    unfold tied at dp
    linarith [mul_le_mul_of_nonneg_left sinB (by positivity : 0 ≤ e⁻¹*(m*e⁻¹))]
  rw [show deriv (fun u => U P t e u w) z = -(exp (2*g z) * (2*deriv g z)) from HD.deriv,
    neg_neg,mul_assoc]
  exact mul_le_mul_of_nonneg_left H (exp_pos _).le

theorem square_margin (d : Data P t e) (hm : 0 < m) (md : TieMargin P m) :
    ∃ c > (0:ℝ), ∀ z ∈ Ioo (0:ℝ) (π/2), ∀ w ∈ Icc (0:ℝ) (π/2),
        c * sin (2*z) ≤ -deriv (fun u => U P t e u w) z := by
  obtain ⟨b,hb,minA⟩ := lower_factor d
  have he := d.scale.1
  let c := min (b*(e⁻¹*(m*e⁻¹))) (1/144)
  refine ⟨c,by unfold c; positivity,?_⟩
  intro z hz w hw
  have hs := sin_pos_of_pos_of_lt_pi (by linarith [hz.1] : 0 < 2*z) (by linarith [hz.2])
  by_cases h : cos (z+w)*cos (z-w) < 0 ∧ radius e (z+w) (z-w) ≤ 4
  · apply le_trans _ (square_margin_cap d hm md hz hw h)
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_right (minA _ _) (by positivity))) hs.le
  have hv := (outside_A_near d h).comp_tendsto
    (show Tendsto (fun u => (u+w,u-w)) (𝓝 z) (𝓝 (z+w,z-w)) from
      ((continuous_id.add continuous_const).prodMk (continuous_id.sub continuous_const)).continuousAt)
  have eq : (fun u => U P t e u w) =ᶠ[𝓝 z] fun u => extU u w t := by
    filter_upwards [hv] with u hu
    change A P t e (u+w) (u-w) = 1/f (cos (u+w)) (cos (u-w)) t at hu
    rw [U,square_pullback,hu,neg_div]
  have hx := cos2_mem z
  have hy := cos2_mem w
  have hc := cos_pos_of_mem_Ioo (x := z) ⟨by linarith [hz.1,pi_pos],hz.2⟩
  have hp := p_pos hx hy d.param (.inl (sq_pos_of_pos hc))
  rw [eq.deriv_eq,(U_deriv hp.ne').deriv,neg_mul,neg_div,neg_neg]
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le) ?_
  rw [le_div_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (periodic_denominator hx hy d.param) 2) hs.le
  have h₂ := mul_le_mul_of_nonneg_left (periodic_bound hx hy d.param) hs.le
  linarith

end Gases.Surface
