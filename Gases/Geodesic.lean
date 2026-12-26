module

public import Gases.Models

public import Mathlib.Tactic.LinearCombination
public import Gases.Traversal
public import Gases.Profile

@[expose] public section
/-! From the unit-speed geodesic equations in the conformal disk to the
scalar cone condition. Cartesian coordinates include crossings of the center. -/
noncomputable section
namespace Gases.Cap
open Set BG

namespace Path
variable (q : Path) (a C : ℝ)
def s (t : ℝ) := (q.x t ^ 2 + q.y t ^ 2) / a
def m (t : ℝ) := q.x t * q.u t + q.y t * q.v t

def S (t : ℝ) := A C (q.s a t) * q.m t
def R (t : ℝ) := h (q.s a t)
def k (t : ℝ) := K a C (q.s a t)
def L (t : ℝ) := -4 / (a * (1 + q.s a t)^2)

/-- The equations v' = |v|² ∇φ - 2 (∇φ · v) v in the chart of (8). -/
structure Geodesic (t : ℝ) : Prop where
  dx : HasDerivAt q.x (q.u t) t
  dy : HasDerivAt q.y (q.v t) t
  du : HasDerivAt q.u (q.L a t * (q.w t * q.x t - 2*q.m t*q.u t)) t
  dv : HasDerivAt q.v (q.L a t * (q.w t * q.y t - 2*q.m t*q.v t)) t
  speed : A C (q.s a t) * q.w t = 1

variable {q a C} {t l r : ℝ}

lemma s_nonneg (q : Path) (ha : 0 < a) (t : ℝ) : 0 ≤ q.s a t := by unfold s; positivity

lemma ds (g : q.Geodesic a C t) : HasDerivAt (q.s a) (2 * q.m t / a) t := by
  convert! ((g.dx.fun_pow 2).add (g.dy.fun_pow 2)).div_const a using 1
  unfold m
  norm_num
  ring

lemma dm (ha : 0 < a) (g : q.Geodesic a C t) :
    HasDerivAt q.m (q.w t + q.L a t * (q.w t * a * q.s a t - 2*q.m t^2)) t := by
  convert! (g.dx.fun_mul g.du).add (g.dy.fun_mul g.dv) using 1
  rw [mul_assoc (q.w t) a, show a * q.s a t = q.x t ^ 2 + q.y t ^ 2 by
    exact mul_div_cancel₀ _ ha.ne']
  unfold m w
  ring

lemma dS (ha : 0 < a) (g : q.Geodesic a C t) : HasDerivAt (q.S a C) (q.R a t) t := by
  have hs := q.s_nonneg ha t
  have pos : 0 < 1 + q.s a t := by linarith
  convert! ((dA C hs).comp t (ds g)).fun_mul (dm ha g) using 1
  simp only [Function.comp_apply, R, h, L]
  field_simp
  linear_combination -a * (1 - q.s a t)^2 * g.speed

lemma field (ha : 0 < a) (g : q.Geodesic a C t) :
    Field (q.k a C) (q.S a C) (q.R a) t := by
  refine ⟨dS ha g, ?_⟩
  have hs := q.s_nonneg ha t
  have pos : 0 < 1 + q.s a t := by linarith
  have := Apos C (q.s a t)
  convert! (dh hs).comp t (ds g) using 1
  unfold k K S
  field_simp
  ring

lemma dk (ha : 0 < a) (g : q.Geodesic a C t) :
    HasDerivAt (q.k a C) (slopeK a C (q.s a t) * (2 * q.m t / a)) t :=
  (dK ha C (q.s_nonneg ha t)).comp t (ds g)

lemma curv_sign (ha : 0 < a) (g : q.Geodesic a C t) (ht : q.s a t < 1)
    (hn : q.m t ≠ 0) : deriv (q.k a C) t * q.S a C t < 0 := by
  have hs : 0 < q.s a t := by
    apply div_pos _ ha
    by_contra! hle
    have hx : q.x t = 0 := by nlinarith [sq_nonneg (q.y t)]
    have hy : q.y t = 0 := by nlinarith [sq_nonneg (q.x t)]
    exact hn (by simp [m,hx,hy])
  rw [(dk ha g).deriv]
  unfold S
  rw [show slopeK a C (q.s a t) * (2*q.m t/a) * (A C (q.s a t) * q.m t) =
       slopeK a C (q.s a t) * (2 * A C (q.s a t) * q.m t ^ 2 / a) by ring]
  have := Apos C (q.s a t)
  exact mul_neg_of_neg_of_pos (K_slope_neg ha C hs ht.le) (by positivity)

/-- A traversal has two boundary contacts and lies in the open disk in between. -/
structure Arc (q : Path) (a C l r : ℝ) : Prop where
  radius : 0 < a
  time : l < r
  geo : ∀ t ∈ Icc l r, q.Geodesic a C t
  enter : q.s a l = 1
  exit : q.s a r = 1
  inside : ∀ t ∈ Ioo l r, q.s a t < 1

theorem Arc.passage (z : q.Arc a C l r) :
    Passage l r (q.k a C) (q.S a C) (q.R a) := by
  have ha := z.radius
  have hd := fun t ht => ds (z.geo t ht)
  obtain ⟨c,lc,cr⟩ := exists_between z.time
  have hc := z.inside c ⟨lc,cr⟩
  obtain ⟨i,hi,di⟩ := slope lc (fun t ht => hd t ⟨ht.1,ht.2.trans cr.le⟩)
  obtain ⟨j,hj,dj⟩ := slope cr (fun t ht => hd t ⟨lc.le.trans ht.1,ht.2⟩)
  rw [z.enter] at di
  rw [z.exit] at dj
  have mi : q.m i < 0 := by
    have e := di.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hc) (sub_pos.mpr lc))
    have h := (div_lt_iff₀ ha).mp e
    linarith
  have mj : 0 < q.m j := by
    have e :
      0 < 2 * q.m j / a := dj.symm ▸ (div_pos (sub_pos.mpr hc) (sub_pos.mpr cr))
    have h := (div_pos_iff_of_pos_right ha).mp e
    linarith
  have hi' : i ∈ Ioo l r := ⟨hi.1,hi.2.trans cr⟩
  have hj' : j ∈ Ioo l r := ⟨lc.trans hj.1,hj.2⟩
  have hp := fun t ht => h_pos (z.inside t ht) (q.s_nonneg ha t)
  refine ⟨z.time,fun t ht => field ha (z.geo t ht),hp,?_,?_,?_,?_,?_,?_,?_⟩
  · have e := incr hi'.1 (fun t ht => dS ha (z.geo t ⟨ht.1,ht.2.trans hi'.2.le⟩))
      (fun t ht => hp t ⟨ht.1,ht.2.trans hi'.2⟩)
    exact e.trans (mul_neg_of_pos_of_neg (Apos _ _) mi)
  · have e := incr hj'.2 (fun t ht => dS ha (z.geo t ⟨hj'.1.le.trans ht.1,ht.2⟩))
      (fun t ht => hp t ⟨hj'.1.trans ht.1,ht.2⟩)
    exact (mul_pos (Apos _ _) mj).trans e
  · simp [R,z.enter,z.exit]
  · simp [k,z.enter,z.exit]
  · intro t ht
    exact (dk ha (z.geo t ht)).differentiableAt.hasDerivAt
  · intro t ht
    by_cases h : q.m t = 0
    · simp [S,h]
    exact (curv_sign ha (z.geo t (Ioo_subset_Icc_self ht)) (z.inside t ht) h).le
  · exact ⟨i,hi',curv_sign ha (z.geo i (Ioo_subset_Icc_self hi')) (z.inside i hi') mi.ne⟩

theorem cone_transfer (z : q.Arc a C l r) {J D : ℝ → ℝ}
    (hj : ∀ t ∈ Icc l r, Field (q.k a C) J D t) :
    J l * D l ≤ J r * D r := z.passage.transfer hj

end Path
end Gases.Cap
