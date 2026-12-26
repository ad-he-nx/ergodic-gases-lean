module

public import Gases.AnalyticTrial
public import Gases.Traversal
public import Gases.Cone

@[expose] public section
/-! Exact scalar limit, including zero limiting depth. Differentiating its
rotational field recovers the Jacobi equation without division by depth. -/
noncomputable section
namespace Gases.Approx.Limit
open Set Filter Topology Real BG
set_option maxHeartbeats 600000
variable {a C c d T s x : ℝ}

def curvature (a C d T w : ℝ) :=
  T^2 * exp (-2*profile C d w) * signedK a d w

def slope (a C d T w : ℝ) :=
  -16*T^2*exp (-2*profile C d w)*(1+d*w)*(3-(1+d*w))/(a*(1+(1+d*w))^5)

lemma drate (h : 0 ≤ 1+d*x) : HasDerivAt (rate d) (4*x/(1+(1+d*x))^3) x := by
  have hp : 0 < 1+(1+d*x) := by linarith
  have hd := (((hasDerivAt_id' x).const_mul d).const_add 1).const_add 1
  convert! ((hasDerivAt_id' x).fun_pow 2).fun_div (hd.fun_pow 2) (pow_ne_zero 2 hp.ne') using 1
  norm_num
  field_simp
  ring

lemma dcurvature (ha : 0 < a) (h : 0 ≤ 1+d*x) (T C : ℝ) :
    HasDerivAt (curvature a C d T) (slope a C d T x) x := by
  have hp : 0 < 1+(1+d*x) := by linarith
  have hd := ((hasDerivAt_id' x).const_mul d).const_add 1
  have he := ((((Cap.dphi C h).comp x hd).const_mul (-2)).exp).const_mul (T^2)
  have he' := ((hasDerivAt_id' x).const_mul (-8)).fun_div
    (((hd.const_add 1).fun_pow 3).const_mul a) (by change a*(1+(1+d*x))^3 ≠ 0; positivity)
  convert! he.fun_mul he' using 1
  simp only [slope,profile,Function.comp_apply,Nat.cast_ofNat]
  field_simp
  ring

structure Exact (a C c : ℝ) where
  d : ℝ
  T : ℝ
  w : Curve
  u : Curve
  J : Curve
  D : Curve
  size : 0 < a
  reach : c ∈ Ioc (0:ℝ) 1
  depth : d ∈ Icc (0:ℝ) 1
  time : 0 < T
  span : ∀ x ∈ I, w x ∈ Icc (-1) c
  start : w 0 = c
  finish : w 1 = c
  cw : ContinuousOn w I
  cu : ContinuousOn u I
  cj : ContinuousOn J I
  cd : ContinuousOn D I
  pos : ∀ x ∈ Io, HasDerivAt w (T*speed a (profile C d (w x))*u x) x
  mom : ∀ x ∈ Io, HasDerivAt u (T*rate d (w x)) x
  field : ∀ x ∈ Io, BG.Field (fun z => curvature a C d T (w z)) J D x
  normal : (J 0)^2 + (D 0)^2 = 1

namespace Exact
variable (s : Exact a C c) {l r : ℝ}

def k (x : ℝ) := curvature a C s.d s.T (s.w x)
def R (x : ℝ) := s.T * rate s.d (s.w x)

lemma range (hx : x ∈ I) : 0 ≤ 1+s.d*s.w x ∧ 1+s.d*s.w x ≤ 2 :=
  ⟨radius_nn s.depth (s.span x hx).1,by
    have H := mul_le_mul_of_nonneg_left ((s.span x hx).2.trans s.reach.2) s.depth.1
    linarith [s.depth.2]⟩

lemma rot (hx : x ∈ Io) : Field s.k s.u s.R x := by
  have ha := s.size
  have hr := (s.range (Ioo_subset_Icc_self hx)).1
  have hp : 0 < 1+(1+s.d*s.w x) := by linarith
  refine ⟨s.mom x hx,?_⟩
  convert! (((drate hr).comp x (s.pos x hx)).const_mul s.T) using 1
  simp only [k,curvature,signedK,speed]
  field_simp
  ring

lemma incR (h : s.w x < 0) (hx : x ∈ I) : 0 < s.R x := by
  have t := s.time
  have hp : 0 < 1+(1+s.d*s.w x) := by linarith [(s.range hx).1]
  unfold R rate
  have := h.ne
  positivity

lemma k_nonpos (hx : x ∈ I) (hw : 0 ≤ s.w x) : s.k x ≤ 0 := by
  have ha := s.size
  have hs := (s.range hx).1
  unfold k curvature signedK
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

lemma k_neg (hx : x ∈ I) (hw : 0 < s.w x) : s.k x < 0 := by
  have ha := s.size
  have ht := s.time
  have hs := (s.range hx).1
  unfold k curvature signedK
  exact mul_neg_of_pos_of_neg (by positivity)
    (div_neg_of_neg_of_pos (by linarith) (by positivity))

lemma k_deriv (hx : x ∈ Io) :
    HasDerivAt s.k (slope a C s.d s.T (s.w x) *
      (s.T*speed a (profile C s.d (s.w x))*s.u x)) x :=
  (dcurvature s.size (s.range (Ioo_subset_Icc_self hx)).1 _ _).comp x (s.pos x hx)

lemma k_sign (hx : x ∈ Io) : deriv s.k x * s.u x ≤ 0 ∧
    (0 < 1+s.d*s.w x → s.u x ≠ 0 → deriv s.k x * s.u x < 0) := by
  have ha := s.size
  have ht := s.time
  have hp := speed_pos ha (profile C s.d (s.w x))
  obtain ⟨hs,hu⟩ := s.range (Ioo_subset_Icc_self hx)
  have hq : 0 < 3-(1+s.d*s.w x) := by linarith
  rw [(s.k_deriv hx).deriv,mul_assoc,mul_assoc,← sq]
  unfold slope
  constructor
  · exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (by norm_num) (sq_nonneg _)) (exp_pos _).le) hs) hq.le) (by positivity)) (by positivity)
  intro hsp hn
  simp only [neg_mul,neg_div]
  exact neg_lt_zero.mpr (by positivity)

lemma passage (hl : l ∈ Io) (hr : r ∈ Io) (hlt : l < r)
    (hwl : s.w l = 0) (hwr : s.w r = 0) (hw : ∀ x ∈ Ioo l r, s.w x < 0) :
    Passage l r s.k s.u s.R := by
  have sub : Icc l r ⊆ Io := fun x hx => ⟨hl.1.trans_le hx.1,hx.2.trans_lt hr.2⟩
  have inc : StrictMonoOn s.u (Icc l r) := by
    intro x hx y hy hxy
    exact BG.incr hxy (fun z hz => s.mom z (sub (Icc_subset_Icc hx.1 hy.2 hz)))
      (fun z hz => s.incR (hw z ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩)
        (Ioo_subset_Icc_self (sub (Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self hz)))))
  have sign : s.u l < 0 ∧ 0 < s.u r := by
    obtain ⟨z,hz,H⟩ := BG.slope hlt (fun z hz => s.pos z (sub hz))
    have ht := s.time
    have hp := speed_pos s.size (profile C s.d (s.w z))
    rw [hwr,hwl,sub_zero,zero_div] at H
    have hu := (mul_eq_zero.mp H).resolve_left (mul_pos ht hp).ne'
    have h₁ := inc (left_mem_Icc.mpr hlt.le) (Ioo_subset_Icc_self hz) hz.1
    have h₂ := inc (Ioo_subset_Icc_self hz) (right_mem_Icc.mpr hlt.le) hz.2
    exact ⟨h₁.trans_eq hu,hu.symm.trans_lt h₂⟩
  refine ⟨hlt,fun z hz => s.rot (sub hz),fun z hz => s.incR (hw z hz)
      (Ioo_subset_Icc_self (sub (Ioo_subset_Icc_self hz))),sign.1,sign.2,
    by simp [R,rate,hwl,hwr],by simp [k,curvature,signedK,hwl,hwr],
    fun z hz => (s.k_deriv (sub hz)).differentiableAt.hasDerivAt,
    fun z hz => (s.k_sign (sub (Ioo_subset_Icc_self hz))).1,?_⟩
  have hu := (s.mom l hl).continuousAt
  have h₁ : ∀ᶠ z in 𝓝 l, s.u z < 0 := hu.eventually (gt_mem_nhds sign.1)
  have hp : ContinuousAt (fun z => 1+s.d*s.w z) l :=
    continuousAt_const.add (continuousAt_const.mul (s.pos l hl).continuousAt)
  have h₂ : ∀ᶠ z in 𝓝 l, 0 < 1+s.d*s.w z := hp.eventually (lt_mem_nhds (by simp [hwl]))
  have hi : ∀ᶠ z in 𝓝[>] l, z ∈ Ioo l r := Ioo_mem_nhdsGT hlt
  obtain ⟨z,hz,hz',hz''⟩ := (hi.and
    ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨z,hz,(s.k_sign (sub (Ioo_subset_Icc_self hz))).2 hz'' hz'.ne⟩

end Exact
end Gases.Approx.Limit

