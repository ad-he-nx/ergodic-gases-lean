module

public import Gases.AnalyticDistance
public import Gases.AnalyticLogMetric

@[expose] public section
/-! A fixed collar beyond each cap. The exact radial profile is valid on
the entire enlarged disk, using ordinary translated coordinates. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface Trig
open scoped ContDiff
set_option maxHeartbeats 600000
variable {e t : ℝ} {p : Point} {P : Scalar} {j : Index}

def rad (e : ℝ) (j : Index) (p : Point) := r j p / size e
def width (e : ℝ) := min (1/2) (size e/16)
def zone (e : ℝ) (j : Index) (p : Point) := rad e j p ≤ 1 + width e

lemma width_pos (ha : 0 < size e) : 0 < width e := by unfold width; positivity
lemma rad_nn (ha : 0 < size e) (j : Index) (p : Point) : 0 ≤ rad e j p :=
  div_nonneg (r_nn j p) ha.le

lemma zone_le (h : zone e j p) : rad e j p ≤ 3/2 := by
  unfold zone width at h
  linarith [min_le_left (1/2) (size e/16)]

lemma zone_dist (ha : 0 < size e) (h : zone e j p) : |rad e j p - 1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [rad_nn ha j p],by linarith [zone_le h]⟩

lemma zone_lower (ha : 0 < size e) (h : zone e j p) : rad e j p < 1 + size e / 8 := by
  unfold zone width at h
  linarith [min_le_right (1/2) (size e/16)]

lemma zone_fold (d : Data P t e) (h : rad e j p < 2) :
    cos p.1 * cos p.2 < 0 ∧ 4 * radius e p.1 p.2 = rad e j p := by
  have hr := (div_lt_iff₀ (size_pos d)).mp h
  unfold r size at hr
  have hc : |p.1-cx j| < π/2 ∧ |p.2-cy j| < π/2 :=
    ⟨by nlinarith [sq_abs (p.1-cx j),sq_nonneg (p.2-cy j),d.scale.1,d.scale.2,pi_pos],
      by nlinarith [sq_abs (p.2-cy j),sq_nonneg (p.1-cx j),d.scale.1,d.scale.2,pi_pos]⟩
  obtain ⟨hn,hs⟩ := near_center hc
  exact ⟨hn,by rw [← fold_radius,Cap.coord,hs]; rfl⟩

lemma zone_eq (d : Data P t e) (h : zone e j p) :
    flat (metricLog P t e) =ᶠ[𝓝 p] fun z => Cap.disk (size e) (z.1-cx j) (z.2-cy j) := by
  have co : Continuous (rad e j) := by unfold rad r; fun_prop
  filter_upwards [co.continuousAt.eventually (gt_mem_nhds
    (by linarith [zone_le h] : rad e j p < 2))] with z hz
  obtain ⟨hn,hs⟩ := zone_fold d hz
  have he : radius e z.1 z.2 ≤ 1 := by linarith
  rw [flat,exact_core d hn he]
  change Cap.radial (size e) (Cap.coord (size e) (fold z.1) (fold z.2)) = _
  rw [fold_radius,hs]; rfl

lemma zone_value (d : Data P t e) (h : zone e j p) :
    metricLog P t e p.1 p.2 = Cap.phi (offset e) (rad e j p) :=
  (zone_eq d h).eq_of_nhds.trans (Cap.radial_inner (size_pos d)
    (rad_nn (size_pos d) j p) (zone_lower (size_pos d) h).le)

lemma zone_gradient (d : Data P t e) (h : zone e j p) :
    gradX (metricLog P t e) p.1 p.2 = -4/(size e*(1+rad e j p)^2)*(p.1-cx j) ∧
    gradY (metricLog P t e) p.1 p.2 = -4/(size e*(1+rad e j p)^2)*(p.2-cy j) := by
  have ha := size_pos d
  have h₁ := (zone_eq d h).comp_tendsto
    (show Tendsto (fun u => (u,p.2)) (𝓝 p.1) (𝓝 p) from
      (continuous_id.prodMk continuous_const).continuousAt)
  have h₂ := (zone_eq d h).comp_tendsto
    (show Tendsto (fun u => (p.1,u)) (𝓝 p.2) (𝓝 p) from
      (continuous_const.prodMk continuous_id).continuousAt)
  have hu := (Cap.ddisk ha (p.1-cx j) (p.2-cy j)).comp p.1 ((hasDerivAt_id' p.1).sub_const (cx j))
  have hv := (Cap.ddisk ha (p.2-cy j) (p.1-cx j)).comp p.2 ((hasDerivAt_id' p.2).sub_const (cy j))
  have hx : (fun u => metricLog P t e u p.2) =ᶠ[𝓝 p.1]
      fun u => Cap.disk (size e) (u-cx j) (p.2-cy j) := h₁
  have hy : (fun u => metricLog P t e p.1 u) =ᶠ[𝓝 p.2]
      fun u => Cap.disk (size e) (u-cy j) (p.1-cx j) := by
    filter_upwards [h₂] with u hu' using hu'.trans (Cap.disk_symm _ _ _)
  have hs : Cap.coord (size e) (p.1-cx j) (p.2-cy j) = rad e j p := rfl
  unfold gradX gradY
  rw [hx.deriv_eq,hy.deriv_eq]
  erw [hu.deriv,hv.deriv,Cap.coord_symm (size e) (p.2-cy j),hs,
    Cap.slope_inner ha (zone_lower ha h).le]
  constructor <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

private lemma shift_d2 (f : ℝ → ℝ) (x c : ℝ) :
    deriv (deriv (fun z => f (z-c))) x = deriv (deriv f) (x-c) := by
  rw [show deriv (fun z => f (z-c)) = fun z => deriv f (z-c) from
    funext (fun z => deriv_comp_sub_const f c z),deriv_comp_sub_const]

private lemma lap_shift (F G : Scalar) (x y c d : ℝ)
    (h : flat F =ᶠ[𝓝 (x,y)] fun z => G (z.1-c) (z.2-d)) :
    lap F x y = lap G (x-c) (y-d) := by
  have H := h.comp_tendsto (show Tendsto (fun u => (u,y)) (𝓝 x) (𝓝 (x,y)) from
    (continuous_id.prodMk continuous_const).continuousAt)
  have H' := h.comp_tendsto (show Tendsto (fun u => (x,u)) (𝓝 y) (𝓝 (x,y)) from
    (continuous_const.prodMk continuous_id).continuousAt)
  have hx : (fun u => F u y) =ᶠ[𝓝 x] fun u => G (u-c) (y-d) := H
  have hy : (fun u => F x u) =ᶠ[𝓝 y] fun u => G (x-c) (u-d) := H'
  rw [lap,hx.deriv.deriv_eq,hy.deriv.deriv_eq,
    shift_d2 (fun z => G z (y-d)),shift_d2 (fun z => G (x-c) z)]
  rfl

lemma zone_lap (d : Data P t e) (h : zone e j p) :
    lap (metricLog P t e) p.1 p.2 = -8*(1-rad e j p)/(size e*(1+rad e j p)^3) := by
  have ha := size_pos d
  have hs : Cap.coord (size e) (p.1-cx j) (p.2-cy j) = rad e j p := rfl
  have hb : Cap.blend (size e) =ᶠ[𝓝 (rad e j p)] Cap.h := by
    filter_upwards [gt_mem_nhds (zone_lower ha h)] with z hz
    simp [Cap.blend,Cap.cut_l ha hz.le]
  rw [lap_shift (metricLog P t e) (Cap.disk (size e)) p.1 p.2 (cx j) (cy j) (zone_eq d h),
    Cap.disk_lap ha,hs,hb.deriv_eq,(Cap.dh (rad_nn ha j p)).deriv]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Gases.Approx.Grid

