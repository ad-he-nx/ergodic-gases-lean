module

public import Gases.AnalyticLimit
public import Gases.Profile

@[expose] public section
/-! The normalized equations for one crossing. Here δ is the maximal inward
depth in normalized squared radius, w=(s−1)/δ, and T=√δ times the duration.
No lower bound on δ is imposed. -/
noncomputable section
namespace Gases.Approx.Limit
open Set Filter Topology Real
set_option maxHeartbeats 600000
variable {a C c ε : ℝ}

def speed (a L : ℝ) := 2 * exp (-2*L) / a
def rate (d w : ℝ) := w^2/(1+(1+d*w))^2
def signedK (a d w : ℝ) := -8*w/(a*(1+(1+d*w))^3)
def profile (C d w : ℝ) := Cap.phi C (1+d*w)

/-- The four functions w,u,J,D are the dynamical variables. L is the
logarithmic factor, V the scaled momentum drift and R the scaled negative
Laplacian. The Jacobi equation is written on [0,1]. -/
structure Trial (a C c ε : ℝ) where
  d : ℝ
  T : ℝ
  w : Curve
  u : Curve
  J : Curve
  D : Curve
  L : Curve
  V : Curve
  R : Curve
  depth : d ∈ Ioc (0:ℝ) 1
  time : 0 < T
  span : ∀ x ∈ I, w x ∈ Icc (-1) c
  start : w 0 = c
  finish : w 1 = c
  center : ∃ t ∈ I, w t = -1 ∧ u t = 0
  metric : ∀ x ∈ I, |L x - profile C d (w x)| ≤ ε
  slope : ∀ x ∈ I, |V x - rate d (w x)| ≤ 4*ε
  rangeV : ∀ x ∈ I, (w x)^2/10 ≤ V x ∧ V x ≤ 2*(w x)^2
  curvature : ∀ x ∈ I, |R x - signedK a d (w x)| ≤ ε
  pos : ∀ x ∈ I, HasDerivAt w (T*speed a (L x)*u x) x
  mom : ∀ x ∈ I, HasDerivAt u (T*V x) x
  jacobi : ∀ x ∈ I, HasDerivAt J (D x) x
  response : ∀ x ∈ I, HasDerivAt D (-(T^2*exp (-2*L x)*R x*J x)) x
  normal : (J 0)^2 + (D 0)^2 = 1

structure Parameters (a c ε : ℝ) : Prop where
  size : 0 < a
  reach : c ∈ Ioc (0:ℝ) 1
  tolerance : ε ≤ 1

lemma radius_nn {d w : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (hw : -1 ≤ w) :
    0 ≤ 1+d*w := by linarith [mul_le_mul_of_nonneg_left hw hd.1,hd.2]

lemma abs_le_one (hc : c ≤ 1) {w : ℝ} (hw : w ∈ Icc (-1) c) : |w| ≤ 1 :=
  abs_le.mpr ⟨hw.1,hw.2.trans hc⟩

def lo (a C : ℝ) := speed a (C+3)
def hi (a C : ℝ) := speed a (C-1)
lemma speed_pos (ha : 0 < a) (L : ℝ) : 0 < speed a L := by unfold speed; positivity
lemma lo_pos (ha : 0 < a) (C : ℝ) : 0 < lo a C := speed_pos ha _
lemma hi_pos (ha : 0 < a) (C : ℝ) : 0 < hi a C := speed_pos ha _
lemma speed_anti (ha : 0 < a) : Antitone (speed a) := by
  intro x y he
  unfold speed
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith)) (by norm_num)) ha.le

namespace Trial
variable (s : Trial a C c ε) (h : Parameters a c ε) {x y : ℝ}
include h

lemma boundsL (hx : x ∈ I) : C-1 ≤ s.L x ∧ s.L x ≤ C+3 := by
  have H := abs_le.mp (s.metric x hx)
  have he := h.tolerance
  have hr := radius_nn (Ioc_subset_Icc_self s.depth) (s.span x hx).1
  have hp : 0 < 1+(1+s.d*s.w x) := by linarith
  have hh : 2/(1+(1+s.d*s.w x)) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  unfold profile Cap.phi at H
  exact ⟨by linarith [H.1,show 0 < 2/(1+(1+s.d*s.w x)) by positivity],by linarith [H.2]⟩

lemma speed_range (hx : x ∈ I) :
    lo a C ≤ speed a (s.L x) ∧ speed a (s.L x) ≤ hi a C :=
  ⟨speed_anti h.size (s.boundsL h hx).2,speed_anti h.size (s.boundsL h hx).1⟩

lemma boundV (hx : x ∈ I) : 0 ≤ s.V x ∧ s.V x ≤ 2 := by
  have hv := s.rangeV x hx
  have hq := abs_le_one h.reach.2 (s.span x hx)
  exact ⟨(by positivity : 0 ≤ (s.w x)^2/10).trans hv.1,
    by nlinarith [sq_abs (s.w x),abs_nonneg (s.w x),hv.2]⟩

lemma boundR (hx : x ∈ I) : |s.R x| ≤ 1 + 8/a := by
  have hc := s.curvature x hx
  have hw := abs_le_one h.reach.2 (s.span x hx)
  have hr := radius_nn (Ioc_subset_Icc_self s.depth) (s.span x hx).1
  have hp := h.size
  have hb : |signedK a s.d (s.w x)| ≤ 8/a := by
    unfold signedK
    rw [abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<8),
      abs_of_pos (by positivity : 0 < a*(1+(1+s.d*s.w x))^3)]
    exact div_le_div₀ (by linarith) (by norm_num; exact hw) hp
      (le_mul_of_one_le_right hp.le (one_le_pow₀ (by linarith)))
  linarith [abs_sub_abs_le_abs_sub (s.R x) (signedK a s.d (s.w x)), h.tolerance]

lemma u_inc : MonotoneOn s.u I := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with he|hl
  · rw [he]
  obtain ⟨z,hz,H⟩ := BG.slope hl (fun z hz => s.mom z (Icc_subset_Icc hx.1 hy.2 hz))
  have hn := mul_nonneg s.time.le (s.boundV h (Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self hz))).1
  rw [eq_div_iff (sub_pos.mpr hl).ne'] at H
  exact sub_nonneg.mp (H ▸ mul_nonneg hn (sub_pos.mpr hl).le)

end Trial
end Gases.Approx.Limit

