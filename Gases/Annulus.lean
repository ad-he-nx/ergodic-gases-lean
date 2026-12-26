module

public import Gases.Jets
public import Gases.Derivatives

@[expose] public section
/-! Curvature of the actual transition annulus. -/
noncomputable section
namespace Gases.Pole
open Real Set Filter Topology
open scoped ContDiff

def bare (e x y : ℝ) := -1/2*log (e^2*r2 x y/2) + e^2*r2 x y/12
def tilt (e x y : ℝ) := -x/r2 x y + e^2*x/6

variable {x y e : ℝ} {C L : ℝ → ℝ}
lemma dr2 (x y : ℝ) : HasDerivAt (fun z => r2 z y) (2*x) x := by
  convert! ((hasDerivAt_id' x).fun_pow 2).add_const (y^2) using 1
  norm_num

lemma dbare (he : e ≠ 0) (hr : 0 < r2 x y) :
    HasDerivAt (fun z => bare e z y) (tilt e x y) x := by
  have H := (dr2 x y).const_mul (e^2)
  convert! (((H.div_const 2).log (by positivity)).const_mul (-1/2)).add
    (H.div_const 12) using 1
  unfold tilt
  field_simp
  ring

lemma dtilt (e : ℝ) (hr : 0 < r2 x y) :
    HasDerivAt (fun z => tilt e z y) ((x^2-y^2)/(r2 x y)^2 + e^2/6) x := by
  have H := hasDerivAt_id' x
  convert! (H.neg.fun_div (dr2 x y) hr.ne').add ((H.const_mul (e^2)).div_const 6) using 1
  simp only [Pi.neg_apply]
  field_simp
  unfold r2
  ring

lemma d2_bare_add {g : ℝ → ℝ} (he : e ≠ 0) (hr : 0 < r2 x y) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun z => bare e z y + e^4*g z)) x =
      (x^2-y^2)/(r2 x y)^2 + e^2/6 + e^4*deriv (deriv g) x := by
  have hr' : ∀ᶠ z in 𝓝 x, 0 < r2 z y := (dr2 x y).continuousAt.eventually (lt_mem_nhds hr)
  have heq : deriv (fun z => bare e z y + e^4*g z) =ᶠ[𝓝 x]
      (fun z => tilt e z y + e^4*deriv g z) := by
    filter_upwards [hr',hg.eventually (by simp)] with z hz hgz
    exact ((dbare he hz).add ((hgz.differentiableAt (by norm_num)).hasDerivAt.const_mul (e^4))).deriv
  have hg' : ContDiffAt ℝ 1 (deriv g) x := hg.derivWithin (by norm_num)
  have hd := (dtilt e hr).add ((hg'.differentiableAt one_ne_zero).hasDerivAt.const_mul (e^4))
  exact (hd.congr_of_eventuallyEq heq).deriv

lemma annulus_lap (he : e ≠ 0) (hr : 0 < r2 x y) {t : ℝ}
    (h : ContDiffAt ℝ 2 (correction C L t) (e,x,y)) :
    lap (annulus C L t e) x y =
      e^2/3 + e^4*dx (dx (correction C L t)) (e,x,y) + e^4*dy (dy (correction C L t)) (e,x,y) := by
  let F := correction C L t
  have gx : ContDiffAt ℝ 2 (fun z => F (e,z,y)) x :=
    h.comp x (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have gy : ContDiffAt ℝ 2 (fun z => F (e,x,z)) y :=
    h.comp y (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have sym : (fun z => annulus C L t e x z) = fun z => bare e z x + e^4*F (e,x,z) := by
    funext z; unfold annulus bare r2; rw [add_comm (x^2)]
  have hs : r2 y x = r2 x y := add_comm _ _
  unfold lap
  rw [sym,d2_bare_add he (hs.symm ▸ hr) gy]
  change deriv (deriv (fun z => bare e z y + e^4 * F (e,z,y))) x + _ = _
  rw [d2_bare_add he hr gx,hs]
  unfold dx dy F
  ring

theorem annulus_negative (he : e ≠ 0) (hr : 0 < r2 x y) {t : ℝ}
    (h : small (correction C L t) (e,x,y)) : gaussian (annulus C L t e) x y < 0 := by
  apply mul_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos _))
  rw [annulus_lap he hr h.1]
  have hx := (abs_lt.mp h.2.1).1
  have hy := (abs_lt.mp h.2.2).1
  have p := sq_pos_of_ne_zero he
  linarith [mul_lt_mul_of_pos_left hx p, mul_lt_mul_of_pos_left hy p]

theorem annulus_uniform (hC : AnalyticAt ℝ C 0) (hL : AnalyticAt ℝ L 0) (t : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x y, r2 x y ∈ Icc (1:ℝ) 4 →
      gaussian (annulus C L t e) x y < 0 := by
  filter_upwards [(uniform_correction hC hL t).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e h he
  intro x y hr
  exact annulus_negative (ne_of_gt he) (zero_lt_one.trans_le hr.1) (h _ (in_box hr.2))

end Gases.Pole
