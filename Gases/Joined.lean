module

public import Gases.Disk
public import Gases.Axis
public import Mathlib.Analysis.Calculus.Deriv.CompMul

@[expose] public section
/-! Local pole replacement in the coordinates (ξ,η) = (εx, εy).
There is an overlap between the pure radial and transition descriptions. -/
noncomputable section
namespace Gases.Pole
open Real Set Filter Topology
open scoped ContDiff

def joined (C L : ℝ → ℝ) (t e x y : ℝ) :=
  Cap.radial (e^2/4) (4*r2 x y) + e^4 * correction C L t (e,x,y)

variable {C L : ℝ → ℝ} {e x y t : ℝ}
lemma radius_bounds (he : e ∈ Ioo (0:ℝ) (1/2)) : 0 < e^2/4 ∧ e^2/4 ≤ 1 :=
  ⟨by have := he.1; positivity,by nlinarith [he.1,he.2]⟩

lemma coord_eq (he : 0 < e) (x y : ℝ) : Cap.coord (e^2/4) (e*x) (e*y) = 4*r2 x y := by
  unfold Cap.coord r2; field_simp

lemma joined_core (C L : ℝ → ℝ) (t : ℝ) (he : 0 < e) (hr : r2 x y ≤ 1) :
    joined C L t e x y = Cap.disk (e^2/4) (e*x) (e*y) := by
  rw [joined,inner_correction C L t e hr,Cap.disk,coord_eq he,mul_zero,add_zero]

lemma joined_outer (C L : ℝ → ℝ) (t : ℝ) (he : e ∈ Ioo (0:ℝ) (1/2)) (hr : 1/2 < r2 x y) :
    joined C L t e x y = annulus C L t e x y := by
  obtain ⟨hp,hu⟩ := radius_bounds he
  rw [joined,Cap.radial_outer hp (by linarith : 1+(e^2/4)/4 ≤ 4*r2 x y), Cap.outside,
    show (e^2/4)*(4*r2 x y) = e^2*r2 x y by ring, annulus,
    Real.log_div (mul_pos (sq_pos_of_pos he.1) (by linarith : 0 < r2 x y)).ne' (by norm_num)]
  ring

lemma deriv2_scale (f : ℝ → ℝ) (e x : ℝ) :
    deriv (deriv (fun z => f (e*z))) x = e^2 * deriv (deriv f) (e*x) := by
  rw [show deriv (fun z => f (e*z)) = fun z => e * deriv f (e*z) from
    funext (fun z => deriv_comp_mul_left e f z)]
  rw [deriv_const_mul_field e,deriv_comp_mul_left e (deriv f),smul_eq_mul,sq,mul_assoc]

lemma gaussian_scale (f : ℝ → ℝ → ℝ) (e x y : ℝ) :
    gaussian (fun u v => f (e*u) (e*v)) x y = e^2*gaussian f (e*x) (e*y) := by
  unfold gaussian lap
  rw [deriv2_scale (fun z => f z (e*y)) e x,deriv2_scale (fun z => f (e*x) z) e y]
  ring

lemma gaussian_congr {f g : ℝ → ℝ → ℝ}
    (h : (fun p : Point => f p.1 p.2) =ᶠ[𝓝 (x,y)] (fun p => g p.1 p.2)) :
    gaussian f x y = gaussian g x y := by
  have hx : (fun z => f z y) =ᶠ[𝓝 x] fun z => g z y :=
    h.comp_tendsto (show Tendsto (fun z => (z,y)) (𝓝 x) (𝓝 (x,y)) from
      (continuous_id.prodMk continuous_const).continuousAt)
  have hy : (fun z => f x z) =ᶠ[𝓝 y] fun z => g x z :=
    h.comp_tendsto (show Tendsto (fun z => (x,z)) (𝓝 y) (𝓝 (x,y)) from
      (continuous_const.prodMk continuous_id).continuousAt)
  unfold gaussian lap
  rw [hx.eq_of_nhds,hx.deriv.deriv_eq,hy.deriv.deriv_eq]

lemma near_core (C L : ℝ → ℝ) (t : ℝ) (he : 0 < e) (hr : r2 x y < 1) :
    (fun p : Point => joined C L t e p.1 p.2) =ᶠ[𝓝 (x,y)]
      (fun p => Cap.disk (e^2/4) (e*p.1) (e*p.2)) := by
  have h : Continuous (fun p : Point => r2 p.1 p.2) := by unfold r2; fun_prop
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds hr)] with p hp
  exact joined_core C L t he hp.le

lemma near_outer (C L : ℝ → ℝ) (t : ℝ) (he : e ∈ Ioo (0:ℝ) (1/2)) (hr : 1/2 < r2 x y) :
    (fun p : Point => joined C L t e p.1 p.2) =ᶠ[𝓝 (x,y)]
      (fun p => annulus C L t e p.1 p.2) := by
  have h : Continuous (fun p : Point => r2 p.1 p.2) := by unfold r2; fun_prop
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hr)] with p hp
  exact joined_outer C L t he hp

theorem joined_curvature (hC : AnalyticAt ℝ C 0) (hL : AnalyticAt ℝ L 0) (t : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x y, r2 x y ≤ 4 →
      (0 ≤ gaussian (joined C L t e) x y ↔ r2 x y ≤ 1/4) := by
  filter_upwards [annulus_uniform hC hL t,Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)]
    with e h he
  intro x y hr
  rcases lt_or_ge (r2 x y) 1 with hl | hl
  · have eq := gaussian_congr (f := joined C L t e)
      (g := fun u v => Cap.disk (e^2/4) (e*u) (e*v)) (near_core C L t he.1 hl)
    obtain ⟨hp,hu⟩ := radius_bounds he
    rw [eq,gaussian_scale, mul_nonneg_iff_of_pos_left (sq_pos_of_pos he.1),
      Cap.disk_range hp hu]
    rw [show (e*x)^2+(e*y)^2 = e^2*r2 x y by unfold r2;ring,
      show e^2/4 = e^2*(1/4) by ring,mul_le_mul_iff_right₀ (sq_pos_of_pos he.1)]
  · have eq := gaussian_congr (f := joined C L t e) (g := annulus C L t e)
      (near_outer C L t he (by linarith : 1/2 < r2 x y))
    rw [eq]
    exact iff_of_false (h x y ⟨hl,hr⟩).not_ge (by linarith)

lemma radial_axis {k : ℝ} (hk : 0 < k) (he : e ∈ Ioo (0:ℝ) (1/2)) (hx : x ≠ 0)
    (hr : k*r2 x y < 1) :
    x * deriv (fun z => Cap.radial (e^2/4) (4*(k*r2 z y))) x < 0 := by
  obtain ⟨hp,hu⟩ := radius_bounds he
  have hn : 0 ≤ 4*(k*r2 x y) := by unfold r2; positivity
  have hd := Cap.inward_force hp hu hn (by linarith)
  have rg := Cap.radial_deriv hp (show -1 < 4*(k*r2 x y) by linarith)
  have d := rg.comp x (((dr2 x y).const_mul k).const_mul 4)
  rw [rg.deriv] at hd
  erw [d.deriv]
  rw [show ∀ z : ℝ, x * (z*(4*(k*(2*x)))) = z * (8*k*x^2) by intros;ring]
  exact mul_neg_of_neg_of_pos hd (by positivity)

theorem joined_forces (hC : AnalyticAt ℝ C 0) (hc : CosExp C) (hL : AnalyticAt ℝ L 0) (t : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x y, x ≠ 0 →
      (r2 x y ≤ 4 → x * deriv (fun z => joined C L t e z y) x < 0) ∧
      (2*r2 x y ≤ 4 → x * deriv (fun z => joined C L t e (z+y) (z-y)) x < 0) := by
  filter_upwards [annulus_forces hC hc hL t, Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)]
    with e h he
  intro x y hx
  have co : Continuous (fun z => r2 z y) := by unfold r2; fun_prop
  have rot : ∀ z, r2 (z+y) (z-y) = 2*r2 z y := by intro z; unfold r2; ring
  constructor
  · intro hr
    rcases lt_or_ge (r2 x y) 1 with hl | hl
    · have hq : (fun z => joined C L t e z y) =ᶠ[𝓝 x]
          (fun z => Cap.radial (e^2/4) (4*(1*r2 z y))) := by
        filter_upwards [co.continuousAt.eventually (gt_mem_nhds hl)] with z hz
        rw [joined,inner_correction C L t e hz.le,mul_zero,add_zero,one_mul]
      rw [hq.deriv_eq]
      exact radial_axis zero_lt_one he hx (by rwa [one_mul])
    · have hq : (fun z => joined C L t e z y) =ᶠ[𝓝 x] (fun z => annulus C L t e z y) := by
        filter_upwards [co.continuousAt.eventually (lt_mem_nhds
          (by linarith : 1/2 < r2 x y))] with z hz using joined_outer C L t he hz
      rw [hq.deriv_eq]
      exact (h x y hx).1 hr
  · intro hr
    have co' : Continuous (fun z => 2*r2 z y) := continuous_const.mul co
    rcases lt_or_ge (2*r2 x y) 1 with hl | hl
    · have hq : (fun z => joined C L t e (z+y) (z-y)) =ᶠ[𝓝 x]
          (fun z => Cap.radial (e^2/4) (4*(2*r2 z y))) := by
        filter_upwards [co'.continuousAt.eventually (gt_mem_nhds hl)] with z hz
        have hle : r2 (z+y) (z-y) ≤ 1 := (rot z).trans_le hz.le
        rw [joined,inner_correction C L t e hle,mul_zero,add_zero,rot]
      rw [hq.deriv_eq]
      exact radial_axis (by norm_num) he hx hl
    · have hq : (fun z => joined C L t e (z+y) (z-y)) =ᶠ[𝓝 x]
          (fun z => annulus C L t e (z+y) (z-y)) := by
        filter_upwards [co'.continuousAt.eventually (lt_mem_nhds
          (by linarith : 1/2 < 2*r2 x y))] with z hz
        exact joined_outer C L t he (hz.trans_eq (rot z).symm)
      rw [hq.deriv_eq]
      exact (h x y hx).2 hr

end Gases.Pole
