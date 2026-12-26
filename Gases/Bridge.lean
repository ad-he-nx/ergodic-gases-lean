module

public import Gases.Fold
public import Gases.Construction

@[expose] public section
/-! Strict cone passage for the geodesic equations of the constructed metric.
All statements in this file concern the scalar variational equation. -/
noncomputable section
namespace Gases.Surface
open Set Real Filter Topology Pole
open Cap (Path)
open scoped ContDiff

variable {P F : ℝ → ℝ → ℝ} {e x y t z a b : ℝ} {q : Path}

def curvatureAlong (F : ℝ → ℝ → ℝ) (q : Path) (z : ℝ) :=
  gaussian F (q.x z) (q.y z)

lemma gaussian_continuous (h : Smooth₂ F) : Continuous (fun p : Point => gaussian F p.1 p.2) := by
  let G := fun z : Space => F z.2.1 z.2.2
  have H : ContDiff ℝ 2 G :=
    ((show ContDiff ℝ ∞ G from ContDiff.comp h contDiff_snd).of_le (WithTop.coe_le_coe.mpr le_top))
  have cx : Continuous (dx (dx G)) := continuous_iff_continuousAt.mpr fun _ =>
    (dx_reg (n := 0) (dx_reg (n := 1) H.contDiffAt)).continuousAt
  have cy : Continuous (dy (dy G)) := continuous_iff_continuousAt.mpr fun _ =>
    (dy_reg (n := 0) (dy_reg (n := 1) H.contDiffAt)).continuousAt
  have H₀ : Continuous (fun p : Point => ((0:ℝ),p)) := continuous_const.prodMk continuous_id
  have hl : Continuous (fun p : Point => lap F p.1 p.2) := (cx.add cy).comp H₀
  have hg : Continuous (fun p : Point => exp (-2 * F p.1 p.2)) :=
    continuous_exp.comp (show Continuous (fun p : Point => -2 * F p.1 p.2) from
      continuous_const.mul h.continuous)
  exact hg.neg.mul hl

lemma along_cont (d : Data P t e) (g : ∀ z, Geodesic (metricLog P t e) q z) :
    Continuous (curvatureAlong (metricLog P t e) q) := by
  have hx : Continuous q.x := continuous_iff_continuousAt.mpr (fun z => (g z).dx.continuousAt)
  have hy : Continuous q.y := continuous_iff_continuousAt.mpr (fun z => (g z).dy.continuousAt)
  have H := gaussian_continuous (F := metricLog P t e) (log_smooth d)
  exact Continuous.comp (g := fun p : Point => gaussian (metricLog P t e) p.1 p.2)
    (f := fun z => (q.x z,q.y z)) H (hx.prodMk hy)

lemma folded_s (e : ℝ) (q : Path) (z : ℝ) :
    (foldPath q).s (size e) z = 4*radius e (q.x z) (q.y z) := fold_radius _ _ _

lemma folded_K (d : Data P t e) (hk : 0 ≤ curvatureAlong (metricLog P t e) q z) :
    curvatureAlong (metricLog P t e) q z = (foldPath q).k (size e) (offset e) z := by
  rw [Cap.Path.k,folded_s]
  exact fold_K d hk

set_option maxHeartbeats 600000 in
lemma folded_equations (d : Data P t e) (g : Geodesic (metricLog P t e) q z)
    (hk : 0 ≤ curvatureAlong (metricLog P t e) q z) :
    (foldPath q).Geodesic (size e) (offset e) z := by
  obtain ⟨neg,hr⟩ := (curvature_locus d _ _).mp hk
  have hx := left_ne_zero_of_mul neg.ne
  have hy := right_ne_zero_of_mul neg.ne
  have sx := sign_sq hx
  have sy := sign_sq hy
  obtain ⟨gx,gy⟩ := fold_grad (q := q) (z := z) d hk
  have hw : (foldPath q).w z = q.w z := by
    simp only [Cap.Path.w,foldPath,mul_pow,sx,sy,one_mul]
  have hm : along (metricLog P t e) q z = (foldPath q).L (size e) z * (foldPath q).m z := by
    rw [along,gx,gy,Cap.Path.m]
    change _ = _ * (fold (q.x z) * (sign (q.x z) * q.u z) + fold (q.y z) * (sign (q.y z) * q.v z))
    ring
  have ha := size_pos d
  constructor
  · exact (fold_d hx).comp _ g.dx
  · exact (fold_d hy).comp _ g.dy
  · have hu := g.du.const_mul (sign (q.x z))
    have ev : (foldPath q).u =ᶠ[𝓝 z] fun r => sign (q.x z) * q.u r := by
      filter_upwards [g.dx.continuousAt.eventually (sign_near hx)] with r h
      exact congrArg (fun c => c*q.u r) h.1
    rw [hw]
    convert! hu.congr_of_eventuallyEq ev using 1
    rw [gx,hm]
    change _ * (_ * fold (q.x z) - _ * (sign (q.x z) * q.u z)) = _
    linear_combination -(foldPath q).L (size e) z * q.w z * fold (q.x z) * sx
  · have hv := g.dv.const_mul (sign (q.y z))
    have ev : (foldPath q).v =ᶠ[𝓝 z] fun r => sign (q.y z) * q.v r := by
      filter_upwards [g.dy.continuousAt.eventually (sign_near hy)] with r h
      exact congrArg (fun c => c*q.v r) h.1
    rw [hw]
    convert! hv.congr_of_eventuallyEq ev using 1
    rw [gy,hm]
    change _ * (_ * fold (q.y z) - _ * (sign (q.y z) * q.v z)) = _
    linear_combination -(foldPath q).L (size e) z * q.w z * fold (q.y z) * sy
  · have eq := exact_core d neg (show radius e (q.x z) (q.y z) ≤ 1 by linarith)
    have ps : (foldPath q).s (size e) z ≤ 1 + size e/8 := by rw [folded_s]; linarith
    have H := Cap.radial_inner ha ((foldPath q).s_nonneg ha z) ps
    change metricLog P t e (q.x z) (q.y z) = Cap.radial (size e) ((foldPath q).s (size e) z) at eq
    rw [hw,Cap.A,show Cap.phi (offset e) ((foldPath q).s (size e) z) =
      metricLog P t e (q.x z) (q.y z) from (eq.trans H).symm]
    exact g.speed

lemma folded_le (d : Data P t e) (hk : 0 ≤ curvatureAlong (metricLog P t e) q z) :
    (foldPath q).s (size e) z ≤ 1 := by
  rw [folded_s]
  linarith [((curvature_locus d (q.x z) (q.y z)).mp hk).2]

lemma folded_edge (d : Data P t e) (hk : curvatureAlong (metricLog P t e) q z = 0) :
    (foldPath q).s (size e) z = 1 := by
  refine (folded_le d hk.ge).eq_or_lt.resolve_right ?_
  intro h
  have hc := (folded_K d hk.ge).symm.trans hk
  exact (Cap.K_pos (size_pos d) (offset e) ((foldPath q).s_nonneg (size_pos d) z) h).ne' hc

theorem crossing_segments (d : Data P t e) (g : ∀ z, Geodesic (metricLog P t e) q z)
    (a b : ℝ) : BG.CapSegments (curvatureAlong (metricLog P t e) q) a b := by
  let k := curvatureAlong (metricLog P t e) q
  intro l _ r _ lr hl hr hpos
  have nn : ∀ z ∈ Icc l r, 0 ≤ k z := by
    have sub : Ioo l r ⊆ {z | 0 ≤ k z} := fun z hz => (hpos z hz).le
    rw [← closure_Ioo lr.ne]
    exact fun _ hz => closure_minimal sub (isClosed_le continuous_const (along_cont d g)) hz
  have hl' := nn l (left_mem_Icc.mpr lr.le)
  have hr' := nn r (right_mem_Icc.mpr lr.le)
  refine ⟨foldPath q,size e,offset e,⟨size_pos d,lr,fun z hz => folded_equations d (g z) (nn z hz),
    folded_edge d (le_antisymm hl hl'),folded_edge d (le_antisymm hr hr'),?_⟩,
    fun z hz => folded_K d (nn z hz)⟩
  intro z hz
  have h := hpos z hz
  apply lt_of_le_of_ne (folded_le d h.le)
  intro heq
  rw [folded_K d h.le,Cap.Path.k,heq,Cap.K_one] at h
  exact lt_irrefl _ h

theorem geodesic_cone (d : Data P t e) (g : ∀ z, Geodesic (metricLog P t e) q z)
    (hab : a < b) (ha : curvatureAlong (metricLog P t e) q a < 0)
    (hb : curvatureAlong (metricLog P t e) q b < 0)
    {J D : ℝ → ℝ} (hj : ∀ z ∈ Icc a b, BG.Field (curvatureAlong (metricLog P t e) q) J D z)
    (hn : J a ≠ 0 ∨ D a ≠ 0) (hin : 0 ≤ J a * D a) : 0 < J b * D b :=
  BG.strict_cone hab (along_cont d g) ha hb (crossing_segments d g a b) hj hn hin

theorem confined_orbit (d : Data P t e) (g : ∀ z, Geodesic (metricLog P t e) q z)
    (hk : ∀ z, 0 ≤ curvatureAlong (metricLog P t e) q z) :
    ∀ z, (foldPath q).s (size e) z = 1 ∧ (foldPath q).m z = 0 :=
  Cap.Path.trapped (size_pos d) (fun z => folded_equations d (g z) (hk z))
    (fun z => folded_le d (hk z))

end Gases.Surface
