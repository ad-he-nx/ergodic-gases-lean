module

public import Gases.Models

public import Gases.Radial
public import Gases.Derivatives
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
/-! The interpolated cap as a smooth function of two Cartesian variables. -/
noncomputable section
namespace Gases.Cap
open Real Set Filter Topology
open scoped ContDiff

def density (a x y : ℝ) := exp (2 * disk a x y)
variable {a : ℝ}

lemma coord_nn (ha : 0 < a) (x y : ℝ) : 0 ≤ coord a x y := by unfold coord; positivity
lemma coord_symm (a x y : ℝ) : coord a x y = coord a y x := by unfold coord; rw [add_comm]
lemma disk_symm (a x y : ℝ) : disk a x y = disk a y x := by unfold disk; rw [coord_symm]

theorem disk_smooth (ha : 0 < a) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => disk a z.1 z.2) := by
  have hc : ContDiff ℝ ∞ (fun z : ℝ × ℝ => coord a z.1 z.2) :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div contDiff_const (fun _ => ha.ne')
  exact (radial_smooth ha).comp_contDiff hc
    (fun z => show -1 < coord a z.1 z.2 by linarith [coord_nn ha z.1 z.2])

lemma dcoord (a x y : ℝ) : HasDerivAt (fun z => coord a z y) (2*x/a) x := by
  convert! (((hasDerivAt_id' x).fun_pow 2).add_const (y^2)).div_const a using 1
  norm_num

lemma ddisk (ha : 0 < a) (x y : ℝ) :
    HasDerivAt (fun z => disk a z y) (radialSlope a (coord a x y) * (2*x/a)) x :=
  (radial_deriv ha (show -1 < coord a x y by linarith [coord_nn ha x y])).comp x (dcoord a x y)

lemma dslope (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (radialSlope a) (deriv (radialSlope a) s) s :=
  ((slope_smooth ha (show -1 < s by linarith)).differentiableAt (by simp)).hasDerivAt

lemma d2disk (ha : 0 < a) (x y : ℝ) :
    deriv (deriv (fun z => disk a z y)) x =
      deriv (radialSlope a) (coord a x y) * (2*x/a)^2 + radialSlope a (coord a x y) * (2/a) := by
  have he : deriv (fun z => disk a z y) = fun z => radialSlope a (coord a z y)*(2*z/a) :=
    funext (fun z => (ddisk ha z y).deriv)
  rw [he]
  have h := (dslope ha (coord_nn ha x y)).comp x (dcoord a x y)
  have f := h.fun_mul (((hasDerivAt_id' x).const_mul 2).div_const a)
  apply HasDerivAt.deriv
  convert! f using 1
  simp only [Function.comp_apply]
  ring

lemma blend_relation (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    deriv (blend a) s = 2*radialSlope a s + 2*s*deriv (radialSlope a) s := by
  rcases hs.eq_or_lt with he|hl
  · rw [← he,(blend_deriv ha le_rfl).deriv,cut_l ha (by linarith),
      slope_inner ha (by linarith)]
    have ev : cut a =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds (show (0:ℝ) < 1+a/8 by linarith)] with z hz using cut_l ha hz.le
    rw [((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ev).deriv]
    norm_num
  have ev : blend a =ᶠ[𝓝 s] (fun z => 1 + 2*z*radialSlope a z) := by
    filter_upwards [lt_mem_nhds hl] with z hz
    rw [← radial_identity ha hz,(radial_deriv ha (show -1 < z by linarith)).deriv]
  have H := (((hasDerivAt_id' s).const_mul 2).fun_mul (dslope ha hl.le)).const_add 1
  rw [(H.congr_of_eventuallyEq ev).deriv]
  ring

theorem disk_lap (ha : 0 < a) (x y : ℝ) :
    lap (disk a) x y = 2 * deriv (blend a) (coord a x y) / a := by
  unfold lap
  rw [show (fun z => disk a x z) = fun z => disk a z x from funext (fun z => disk_symm _ _ _),
    d2disk ha,d2disk ha,coord_symm a y x,blend_relation ha (coord_nn ha x y)]
  unfold coord
  field_simp
  ring

theorem disk_curvature (ha : 0 < a) (x y : ℝ) :
    gaussian (disk a) x y = radialK a (coord a x y) := by
  rw [gaussian,disk_lap ha]
  unfold radialK disk
  rw [neg_mul 2,exp_neg]
  ring

theorem disk_range (ha : 0 < a) (ha' : a ≤ 1) (x y : ℝ) :
    0 ≤ gaussian (disk a) x y ↔ x^2+y^2 ≤ a := by
  rw [disk_curvature ha,cap_range ha ha' (coord_nn ha x y),coord,div_le_iff₀ ha,one_mul]

theorem disk_force (ha : 0 < a) (ha' : a ≤ 1) {x y : ℝ} (hr : x^2+y^2 ≤ 4*a) (hx : x ≠ 0) :
    0 < x * deriv (fun z => -density a z y) x := by
  have hs := coord_nn ha x y
  have hl := inward_force ha ha' hs ((div_le_iff₀ ha).mpr hr)
  rw [(radial_deriv ha (show -1 < coord a x y by linarith)).deriv] at hl
  have hd := (((ddisk ha x y).const_mul 2).exp).neg
  erw [hd.deriv]
  have he : 0 < (4 * exp (2 * disk a x y) * (-radialSlope a (coord a x y)) * x^2)/a :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (exp_pos _)) (neg_pos.mpr hl))
      (sq_pos_of_ne_zero hx)) ha
  convert! he using 1
  ring

end Gases.Cap
