module

public import Gases.AnalyticDrift

@[expose] public section
/-! Exterior and separation of the enlarged disks on the universal cover. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface Trig
set_option maxHeartbeats 600000
variable {e t x : ℝ} {p : Point} {P : Scalar}

lemma zone_coords (d : Data P t e) {j : Index} (h : zone e j p) :
    |p.1-cx j| < π/2 ∧ |p.2-cy j| < π/2 := by
  have hr := (div_le_iff₀ (size_pos d)).mp (zone_le h)
  unfold r size at hr
  constructor
  · nlinarith [sq_abs (p.1-cx j),sq_nonneg (p.2-cy j),d.scale.1,d.scale.2,pi_pos]
  · nlinarith [sq_abs (p.2-cy j),sq_nonneg (p.1-cx j),d.scale.1,d.scale.2,pi_pos]

private lemma equal_multiple {m n : ℤ} (hm : |x - m*π| < π/2) (hn : |x - n*π| < π/2) :
    m = n := by
  have lt {i k : ℤ} (hi : |x - i*π| < π/2) (hk : |x - k*π| < π/2) : i ≤ k := by
    by_contra! h
    have hh : (k : ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show k+1 ≤ i by omega)
    linarith [(abs_lt.mp hi).1,(abs_lt.mp hk).2,mul_le_mul_of_nonneg_right hh pi_pos.le]
  exact le_antisymm (lt hm hn) (lt hn hm)

theorem disjoint_zone (d : Data P t e) (_hsize : size e ≤ 1) {i j : Index} {p : Point}
    (hi : zone e i p) (hj : zone e j p) : i = j := by
  obtain ⟨a,b⟩ := zone_coords d hi
  obtain ⟨c,f⟩ := zone_coords d hj
  rw [← first_c] at a c
  rw [← second_c] at b f
  have h₁ := equal_multiple a c
  have h₂ := equal_multiple b f
  unfold first at h₁
  unfold second at h₂
  exact Prod.ext (by omega) (by omega)

private lemma choose_multiple (hx : cos x ≠ 0) : ∃ n : ℤ, |x-n*π| < π/2 := by
  obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos x (-(π/2))
  rw [zsmul_eq_mul] at h
  refine ⟨n,abs_lt.mpr ⟨?_,by linarith [h.2]⟩⟩
  refine lt_of_le_of_ne h.1 ?_
  intro he
  have h0 : cos (x-n*π) = 0 := by rw [← he,cos_neg,cos_pi_div_two]
  rw [cos_sub_int_mul_pi] at h0
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) hx h0

theorem cover_fold (e : ℝ) (h : cos p.1 * cos p.2 < 0) :
    ∃ j, rad e j p = 4 * radius e p.1 p.2 := by
  obtain ⟨m,hm⟩ := choose_multiple (left_ne_zero_of_mul h.ne)
  obtain ⟨n,hn⟩ := choose_multiple (right_ne_zero_of_mul h.ne)
  have hc := mul_pos (cos_pos_of_mem_Ioo (abs_lt.mp hm)) (cos_pos_of_mem_Ioo (abs_lt.mp hn))
  rw [show cos (p.1-m*π)*cos (p.2-n*π) =
      cos (((m+n:ℤ):ℝ)*π)*(cos p.1*cos p.2) by
    rw [cos_sub_int_mul_pi,cos_sub_int_mul_pi,cos_int_mul_pi,
      zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
    ring] at hc
  obtain ⟨i,hi|hi⟩ := Int.even_or_odd' (m+n)
  · rw [hi,show ((2*i:ℤ):ℝ)*π = i*(2*π) by push_cast; ring,cos_int_mul_two_pi] at hc
    linarith
  let j : Index := (i,i-n)
  have hf : first j = m := by unfold first j; dsimp; omega
  have hg : second j = n := by unfold second j; dsimp; omega
  refine ⟨j,?_⟩
  rw [rad,r,← first_c,← second_c,hf,hg,← fold_sq hm,← fold_sq hn,← fold_radius,Cap.coord]

/-! A uniform exterior margin for the Laplacian. The maximum below
adds a positive term precisely in the enlarged open disks and
coincides with the Laplacian outside those disks. -/
def exteriorMargin (P : Scalar) (t e : ℝ) (p : Point) :=
  max (trace (flat (metricLog P t e)) p)
    (min (-(cos p.1*cos p.2)) (1+width e-4*radius e p.1 p.2))

lemma margin_pos (d : Data P t e) (p : Point) : 0 < exteriorMargin P t e p := by
  rw [exteriorMargin,trace_lap (log_smooth d)]
  rcases lt_or_ge (gaussian (metricLog P t e) p.1 p.2) 0 with h|h
  · rw [gaussian,neg_mul,neg_lt_zero] at h
    exact lt_max_of_lt_left (pos_of_mul_pos_right h (exp_pos _).le)
  obtain ⟨neg,hr⟩ := (curvature_locus d _ _).mp h
  exact lt_max_of_lt_right (lt_min (neg_pos.mpr neg)
    (by linarith [width_pos (size_pos d)]))

lemma margin_cont (d : Data P t e) : Continuous (exteriorMargin P t e) := by
  have H : Reg (flat (metricLog P t e)) := log_smooth d
  have ct : Continuous (trace (flat (metricLog P t e))) :=
    (dir_reg (dir_reg H _) _).continuous.add (dir_reg (dir_reg H _) _).continuous
  exact ct.max ((show Continuous (fun p : Point => -(cos p.1*cos p.2)) by fun_prop).min
    (continuous_const.sub (continuous_const.mul (radius_cont e))))

lemma margin_period (d : Data P t e) : torus (exteriorMargin P t e) := by
  have h : torus (flat (metricLog P t e)) := by
    rw [← logarithm_A]
    have a := torus_symm (symm_A d)
    exact ⟨fun x y => congrArg (fun z => 1/2*log z) (a.1 x y),
      fun x y => congrArg (fun z => 1/2*log z) (a.2 x y)⟩
  have a := (h.dir_inv (axis true)).dir_inv (axis true)
  have b := (h.dir_inv (axis false)).dir_inv (axis false)
  constructor <;> intro x y <;> simp only [exteriorMargin,trace,a.1,a.2,b.1,b.2,
    cos_add_two_pi,radius,localCoord,sin_add_two_pi]

lemma margin_lower_bound (d : Data P t e) :
    ∃ δ > 0, ∀ p : Point, (∀ j, 1 + width e ≤ rad e j p) →
      δ ≤ lap (metricLog P t e) p.1 p.2 := by
  let f := exteriorMargin P t e
  have b : torus (fun p => (f p)⁻¹) :=
    ⟨fun x y => congrArg Inv.inv ((margin_period d).1 x y),
      fun x y => congrArg Inv.inv ((margin_period d).2 x y)⟩
  obtain ⟨C,hC,H⟩ := b.bound ((margin_cont d).inv₀ (fun p => (margin_pos d p).ne'))
  refine ⟨C⁻¹,inv_pos.mpr hC,fun p hp => ?_⟩
  have hδ : C⁻¹ ≤ exteriorMargin P t e p :=
    (inv_le_comm₀ hC (margin_pos d p)).mpr ((le_abs_self _).trans (H p))
  rw [exteriorMargin,trace_lap (log_smooth d)] at hδ
  rcases le_max_iff.mp hδ with H|H
  · exact H
  obtain ⟨hx,hy⟩ := le_min_iff.mp H
  obtain ⟨j,hj⟩ := cover_fold e (neg_pos.mp ((inv_pos.mpr hC).trans_le hx))
  linarith [hp j,inv_pos.mpr hC]

theorem exterior (d : Data P t e) (hsize : size e ≤ 1)
    (hA : ∀ᶠ n in atTop, Approximant P t e n) :
    ∀ᶠ n in atTop, ∀ p : Point, (∀ j, 1 + width e ≤ rad e j p) →
      gaussian (geoLog P t e n) p.1 p.2 < 0 := by
  obtain ⟨δ,hδ,H⟩ := margin_lower_bound d
  filter_upwards [control d hsize hδ hA] with n hn p hp
  rw [gaussian,neg_mul,neg_lt_zero]
  exact mul_pos (exp_pos _) (by linarith [H p hp,(abs_lt.mp (hn.global p)).1])

end Gases.Approx.Grid
