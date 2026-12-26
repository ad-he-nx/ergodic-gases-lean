module

public import Gases.AnalyticExtension
public import Gases.Fold

@[expose] public section
/-! Local analyticity, including a neighborhood of both cap circles. -/
noncomputable section
namespace Gases.Approx
open Real Set Filter Topology Pole Surface
set_option maxHeartbeats 600000
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {P F G : Scalar} {δ e t x y : ℝ}

lemma analytic_fold (hx : cos x ≠ 0) : AnalyticAt ℝ fold x := by
  let L : ℝ → ℝ := fun z => fold x + (z-x)*Surface.sign x
  have ha : AnalyticAt ℝ L x := by unfold L; fun_prop
  refine ha.congr ?_
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (sign_near hx)
  have hl (z : ℝ) : HasDerivAt L (Surface.sign x) z := by
    simpa [L] using! (((hasDerivAt_id' z).sub_const x).mul_const (Surface.sign x)).const_add (fold x)
  have hs : (Metric.ball x r).EqOn L fold := by
    refine Metric.isOpen_ball.eqOn_of_deriv_eq (𝕜 := ℝ)
      (convex_ball x r).isPreconnected (fun z _ => (hl z).differentiableAt.differentiableWithinAt)
      (fun z hz => (fold_d (h hz).2).differentiableAt.differentiableWithinAt) ?_
      (Metric.mem_ball_self hr) (by simp [L])
    intro z hz
    rw [(hl z).deriv,(fold_d (h hz).2).deriv,(h hz).1]
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz using hs hz

lemma analytic_core (d : Data P t e) (h : cos x*cos y < 0) (hr : radius e x y ≤ 1/4) :
    AnalyticAt ℝ (fun p : Point => A P t e p.1 p.2) (x,y) := by
  have hx := analytic_fold (left_ne_zero_of_mul h.ne)
  have hy := analytic_fold (right_ne_zero_of_mul h.ne)
  have ha := size_pos d
  let S : Point → ℝ := fun p => Cap.coord (size e) (fold p.1) (fold p.2)
  have hs : AnalyticAt ℝ S (x,y) := by
    have ax : AnalyticAt ℝ (fun p : Point => fold p.1) (x,y) := AnalyticAt.comp (x := (x,y)) (g := fold) (f := fun p : Point => p.1) hx analyticAt_fst
    have ay : AnalyticAt ℝ (fun p : Point => fold p.2) (x,y) := AnalyticAt.comp (x := (x,y)) (g := fold) (f := fun p : Point => p.2) hy analyticAt_snd
    exact ((ax.pow 2).add (ay.pow 2)).div_const
  have hn : 0 < 1 + S (x,y) := add_pos_of_pos_of_nonneg one_pos (Cap.coord_nn ha _ _)
  have hp : AnalyticAt ℝ (fun p : Point => Cap.phi (offset e) (S p)) (x,y) :=
    analyticAt_const.add (analyticAt_const.div (analyticAt_const.add hs) hn.ne')
  have hf : AnalyticAt ℝ (fun p : Point => metricLog P t e p.1 p.2) (x,y) := by
    have H := core_near d ((curvature_locus d x y).mpr ⟨h,hr⟩)
    have hu : S (x,y) < 1 + size e / 8 := by
      change Cap.coord (size e) (fold x) (fold y) < _
      rw [fold_radius]; linarith
    refine hp.congr ?_
    filter_upwards [H,hs.continuousAt.eventually (gt_mem_nhds hu)] with p hp' hS
    exact (Cap.radial_inner ha (Cap.coord_nn ha (fold p.1) (fold p.2)) hS.le).symm.trans hp'.symm
  exact (analyticAt_const.mul hf).rexp'

/-- In particular, the quotient extends analytically at all points of each
circle, on the full universal cover, with the original scale and center. -/
theorem analytic_near_caps (d : Data P t e) (h : cos x*cos y < 0) (hr : radius e x y ≤ 1/4) :
    AnalyticAt ℝ (fun p : Point => extend P t e p.1 p.2) (x,y) := by
  have hn : H x y ≠ 0 :=
    fun h' => H_outside e h' ⟨h,by linarith⟩
  have H := (analytic_core d h hr).sub (star_analytic d.param (x,y))
  exact (H.div (H_analytic (x,y)) hn).congr (extend_at_nonzero P t e hn).symm

end Gases.Approx

