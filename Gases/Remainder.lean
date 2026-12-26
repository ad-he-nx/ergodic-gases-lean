module

public import Gases.Models

public import Gases.Taylor
public import Gases.Splice
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
/-! A smooth correction on the fixed annulus, including at scale zero.
The smooth cutoff is applied to squared radius, so that its values are
zero on r ≤ ε and one on r ≥ 2ε. -/
noncomputable section
namespace Gases.Pole
open Real Set Filter Topology
open scoped ContDiff

abbrev Space := ℝ × Point

def cutoff (x y : ℝ) := smoothTransition ((r2 x y-1)/3)
def correction (C L : ℝ → ℝ) (t : ℝ) (z : Space) :=
  cutoff z.2.1 z.2.2 * remPhi C L t z.1 z.2.1 z.2.2
def annulus (C L : ℝ → ℝ) (t e x y : ℝ) :=
  -1/2*log (e^2*r2 x y/2) + e^2*r2 x y/12 + e^4*correction C L t (e,x,y)

variable {C L : ℝ → ℝ} {e x y : ℝ}
lemma inner_correction (C L : ℝ → ℝ) (t e : ℝ) (hr : r2 x y ≤ 1) :
    correction C L t (e,x,y) = 0 := by
  have hc := smoothTransition.zero_of_nonpos (show (r2 x y-1)/3 ≤ 0 by linarith)
  simp [correction,cutoff,hc]

lemma outer_correction (hc : CosExp C) (hl : LogExp L) (t : ℝ) (he : e ≠ 0)
    (hr : 4 ≤ r2 x y) (hf : 0 < f (cos (e*x)) (-cos (e*y)) t) :
    annulus C L t e x y = -1/2 * log (f (cos (e*x)) (-cos (e*y)) t) := by
  have hu := smoothTransition.one_of_one_le (show 1 ≤ (r2 x y-1)/3 by linarith)
  rw [log_expansion hc hl t e x y he (by linarith) hf]
  simp [annulus,correction,cutoff,hu]

lemma smooth_rem (hC : AnalyticAt ℝ C 0) (hL : AnalyticAt ℝ L 0) (t : ℝ)
    (hr : 0 < r2 x y) : ContDiffAt ℝ ∞ (correction C L t) (0,x,y) := by
  let z : Space := (0,x,y)
  let E : Space → ℝ := Prod.fst
  let X : Space → ℝ := fun p => p.2.1
  let Y : Space → ℝ := fun p => p.2.2
  have he : ContDiffAt ℝ ∞ E z := contDiffAt_fst
  have hx : ContDiffAt ℝ ∞ X z := contDiffAt_fst.comp z contDiffAt_snd
  have hy : ContDiffAt ℝ ∞ Y z := contDiffAt_snd.comp z contDiffAt_snd
  have g : ContDiffAt ℝ ∞ (fun p => r2 (X p) (Y p)) z := (hx.pow 2).add (hy.pow 2)
  have hc : ContDiffAt ℝ ∞ (fun p => cutoff (X p) (Y p)) z :=
    smoothTransition.contDiffAt.comp z ((g.sub contDiffAt_const).div_const 3)
  have hcx : ContDiffAt ℝ ∞ (fun p => C (E p * X p)) z := by
    have H : ContDiffAt ℝ ∞ C (E z * X z) := by simpa [E,z] using! hC.contDiffAt (n := ∞)
    exact H.comp z (he.mul hx)
  have hcy : ContDiffAt ℝ ∞ (fun p => C (E p * Y p)) z := by
    have H : ContDiffAt ℝ ∞ C (E z * Y z) := by simpa [E,z] using! hC.contDiffAt (n := ∞)
    exact H.comp z (he.mul hy)
  have qx : ContDiffAt ℝ ∞ (fun p => q C (E p) (X p)) z :=
    ((hx.pow 4).neg.div_const 24).sub (((he.pow 2).mul (hx.pow 6)).mul hcx)
  have qy : ContDiffAt ℝ ∞ (fun p => q C (E p) (Y p)) z :=
    ((hy.pow 4).neg.div_const 24).sub (((he.pow 2).mul (hy.pow 6)).mul hcy)
  have wx : ContDiffAt ℝ ∞ (fun p => w C (E p) (X p)) z :=
    ((hx.pow 2).div_const 2).add ((he.pow 2).mul qx)
  have wy : ContDiffAt ℝ ∞ (fun p => w C (E p) (Y p)) z :=
    ((hy.pow 2).div_const 2).add ((he.pow 2).mul qy)
  have hb : ContDiffAt ℝ ∞ (fun p => base C (E p) (X p) (Y p)) z :=
    (wx.add wy).add ((he.pow 2).mul ((((wx.pow 2).add
      ((contDiffAt_const.mul wx).mul wy)).add (wy.pow 2)).neg.div_const 6))
  have rb : ContDiffAt ℝ ∞ (fun p => remB C (E p) (X p) (Y p)) z :=
    (((hx.pow 6).neg.mul hcx).sub ((hy.pow 6).mul hcy)).sub
      (((((wx.add ((hx.pow 2).div_const 2)).mul qx).add
        (contDiffAt_const.mul ((wx.mul qy).add (qx.mul ((hy.pow 2).div_const 2))))).add
        ((wy.add ((hy.pow 2).div_const 2)).mul qy)).div_const 6)
  have rf : ContDiffAt ℝ ∞ (fun p => remF C t (E p) (X p) (Y p)) z :=
    rb.add ((contDiffAt_const.mul ((contDiffAt_const.sub
      ((he.pow 2).mul (wx.add wy))).pow 2)).mul (hb.pow 3))
  have rr : ContDiffAt ℝ ∞ (fun p => 2 * remF C t (E p) (X p) (Y p) / r2 (X p) (Y p)) z :=
    (contDiffAt_const.mul rf).div g hr.ne'
  have hu : ContDiffAt ℝ ∞ (fun p => remU C t (E p) (X p) (Y p)) z :=
    (g.neg.div_const 6).add ((he.pow 2).mul rr)
  have hl : ContDiffAt ℝ ∞ L (E z ^2 * remU C t (E z) (X z) (Y z)) := by
    simpa [E,z] using! hL.contDiffAt (n := ∞)
  exact hc.mul (contDiffAt_const.mul (rr.add ((hu.pow 2).mul (hl.comp z ((he.pow 2).mul hu)))))

theorem correction_smooth (hC : AnalyticAt ℝ C 0) (hL : AnalyticAt ℝ L 0)
    (t x y : ℝ) : ContDiffAt ℝ ∞ (correction C L t) (0,x,y) := by
  by_cases h : 0 < r2 x y
  · exact smooth_rem hC hL t h
  have hg : Continuous (fun z : Space => r2 z.2.1 z.2.2) := by unfold r2; fun_prop
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  have hr : r2 x y < 1 := by linarith
  filter_upwards [hg.continuousAt.eventually (gt_mem_nhds hr)] with z hz
  exact inner_correction C L _ _ hz.le

end Gases.Pole
