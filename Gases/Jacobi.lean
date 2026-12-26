module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Scalar Jacobi fields and passage through a monotone curvature cap.
The proof uses the Wronskian and an energy identity, avoiding singular
Riccati coordinates. The cone is described by J J' ≥ 0. -/
noncomputable section
namespace Gases.BG
open Set Filter Topology

def Field (k J D : ℝ → ℝ) (x : ℝ) : Prop :=
  HasDerivAt J (D x) x ∧ HasDerivAt D (-(k x * J x)) x

variable {a b T : ℝ} {k S R J D : ℝ → ℝ}

lemma slope {f g : ℝ → ℝ} (hab : a < b) (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x) :
    ∃ c ∈ Ioo a b, g c = (f b - f a)/(b-a) :=
  exists_hasDerivAt_eq_slope f g hab (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))

lemma incr {f g : ℝ → ℝ} (hab : a < b) (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (pos : ∀ x ∈ Ioo a b, 0 < g x) : f a < f b := by
  obtain ⟨x,hx,h⟩ := slope hab hd
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp (h ▸ pos x hx))

lemma decr {f g : ℝ → ℝ} (hab : a < b) (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (neg : ∀ x ∈ Ioo a b, g x ≤ 0) : f b ≤ f a := by
  obtain ⟨x,hx,h⟩ := slope hab hd
  by_contra! hlt
  exact (neg x hx).not_gt (h.symm ▸ div_pos (sub_pos.mpr hlt) (sub_pos.mpr hab))

/-- Burns–Gerber Lemma 1.5, with strict increase for every nonsingular field. -/
theorem exterior (hab : a < b) (hj : ∀ x ∈ Icc a b, Field k J D x)
    (hk : ∀ x ∈ Ioo a b, k x < 0) (hn : ∀ x ∈ Ioo a b, J x ≠ 0 ∨ D x ≠ 0) :
    J a * D a < J b * D b := by
  apply incr (f := fun x => J x * D x) (g := fun x => D x * D x + J x * -(k x * J x)) hab
  · intro x hx
    exact (hj x hx).1.mul (hj x hx).2
  · intro x hx
    rw [show D x * D x + J x * -(k x * J x) = D x ^ 2 + (-k x) * J x ^ 2 by ring]
    have h := neg_pos.mpr (hk x hx)
    rcases hn x hx with hJ | hD
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h (sq_pos_of_ne_zero hJ))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hD) (mul_nonneg h.le (sq_nonneg _))

lemma wronskian (hab : a ≤ b) (hs : ∀ x ∈ Icc a b, Field k S R x)
    (hj : ∀ x ∈ Icc a b, Field k J D x) :
    R a * J a - S a * D a = R b * J b - S b * D b := by
  rcases hab.eq_or_lt with rfl | lt
  · rfl
  let W := fun x => R x * J x - S x * D x
  have hd : ∀ x ∈ Icc a b, HasDerivAt W 0 x := by
    intro x hx
    obtain ⟨s,r⟩ := hs x hx
    obtain ⟨j,d⟩ := hj x hx
    convert! (r.mul j).sub (s.mul d) using 1
    ring
  obtain ⟨x,_,h⟩ := slope (g := fun _ => 0) lt hd
  have he := (div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr lt.ne')
  exact (sub_eq_zero.mp he).symm

/-- If the C-component ends positive and with negative slope, C/S stays
positive all the way back to the turning point. -/
lemma ratio_pos (hs : ∀ x ∈ Icc 0 T, Field k S R x)
    (hj : ∀ x ∈ Icc 0 T, Field k J D x)
    (hS : ∀ x ∈ Ioc 0 T, 0 < S x) (hr : R T = 0)
    (hJ : 0 < J T) (hD : D T < 0) :
    ∀ x ∈ Ioc 0 T, 0 < J x := by
  intro x hx
  have hT := hS T ⟨hx.1.trans_le hx.2,le_rfl⟩
  have hlt : 0 < R T * J T - S T * D T := by
    rw [hr,zero_mul,zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hT hD)
  rcases hx.2.eq_or_lt with h | h
  · exact h.symm ▸ hJ
  have dec : J T / S T ≤ J x / S x := by
    apply decr (f := J / S) (g := fun y => (D y * S y - J y * R y) / S y ^ 2) h
    · intro y hy
      have hy' : y ∈ Ioc 0 T := ⟨hx.1.trans_le hy.1,hy.2⟩
      have hy'' : y ∈ Icc 0 T := Ioc_subset_Icc_self hy'
      exact (hj y hy'').1.div (hs y hy'').1 (hS y hy').ne'
    · intro y hy
      have sub := Icc_subset_Icc (hx.1.trans hy.1).le (le_refl T)
      have e := wronskian hy.2.le (fun z hz => hs z (sub hz)) (fun z hz => hj z (sub hz))
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  exact (div_pos_iff_of_pos_right (hS x hx)).mp ((div_pos hJ hT).trans_le dec)

/-- The derivative of R D + k S J equals k' S J. -/
lemma energy {x c : ℝ} (hs : Field k S R x) (hj : Field k J D x)
    (hk : HasDerivAt k c x) :
    HasDerivAt (fun y => R y * D y + k y * S y * J y) (c * S x * J x) x := by
  convert! (hs.2.mul hj.2).add ((hk.mul hs.1).mul hj.1) using 1
  simp only [Pi.mul_apply]
  ring

/-- Scalar hypotheses on a symmetric cap crossing. R is the derivative
of the Jacobi field S obtained by rotating the geodesic. -/
structure Crossing (T : ℝ) (k S R : ℝ → ℝ) : Prop where
  time : 0 < T
  symm : ∀ x ∈ Icc 0 T, k (-x) = k x
  curv : ∀ x ∈ Icc 0 T, HasDerivAt k (deriv k x) x
  mono : ∀ x ∈ Ioo 0 T, deriv k x ≤ 0
  peak : 0 < k 0
  edge : k T = 0
  sol : ∀ x ∈ Icc (-T) T, Field k S R x
  zero : S 0 = 0
  pos : ∀ x ∈ Ioc 0 T, 0 < S x
  odd : S (-T) = -S T
  left : R (-T) = 0
  right : R T = 0

lemma Crossing.half (h : Crossing T k S R) : ∀ x ∈ Icc 0 T, Field k S R x :=
  fun x hx => h.sol x ⟨(neg_nonpos.mpr h.time.le).trans hx.1,hx.2⟩

lemma no_positive_end (h : Crossing T k S R) (hj : ∀ x ∈ Icc 0 T, Field k J D x)
    (hd : D 0 = 0) (hJ : 0 < J T) (hD : D T < 0) : False := by
  have pos := ratio_pos h.half hj h.pos h.right hJ hD
  let E := fun x => R x * D x + k x * S x * J x
  let dE := fun x => deriv k x * S x * J x
  have ed : ∀ x ∈ Icc 0 T, HasDerivAt E (dE x) x :=
    fun x hx => energy (h.half x hx) (hj x hx) (h.curv x hx)
  have dn : ∀ x ∈ Ioo 0 T, dE x ≤ 0 := by
    intro x hx
    have mem := Ioo_subset_Ioc_self hx
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (h.mono x hx) (h.pos x mem).le) (pos x mem).le
  have e0 : E 0 = 0 := by simp [E, h.zero, hd]
  have eT : E T = 0 := by simp [E, h.right, h.edge]
  have ez : ∀ x ∈ Ioo 0 T, E x = 0 := by
    intro x hx
    have upper := decr hx.1 (fun z hz => ed z ⟨hz.1,hz.2.trans hx.2.le⟩)
      (fun z hz => dn z ⟨hz.1,hz.2.trans hx.2⟩)
    have lower := decr hx.2 (fun z hz => ed z ⟨hx.1.le.trans hz.1,hz.2⟩)
      (fun z hz => dn z ⟨hx.1.trans hz.1,hz.2⟩)
    exact le_antisymm (upper.trans_eq e0) (eT.symm.trans_le lower)
  obtain ⟨x,hx,hk⟩ := slope h.time h.curv
  have dk : deriv k x < 0 := by
    rw [hk,h.edge]
    exact div_neg_of_neg_of_pos (sub_neg.mpr h.peak) (sub_pos.mpr h.time)
  have nz : dE x < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos dk (h.pos x (Ioo_subset_Ioc_self hx))) (pos x (Ioo_subset_Ioc_self hx))
  have ev : (fun _ => (0:ℝ)) =ᶠ[𝓝 x] E := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz using (ez z hz).symm
  exact nz.ne (((ed x (Ioo_subset_Icc_self hx)).congr_of_eventuallyEq ev).unique
    (hasDerivAt_const _ _))

lemma reflectSum (h : Crossing T k S R) (hj : ∀ x ∈ Icc (-T) T, Field k J D x) (c : ℝ) :
    ∀ x ∈ Icc 0 T, Field k (fun y => c*(J y + J (-y))) (fun y => c*(D y - D (-y))) x := by
  intro x hx
  obtain ⟨j,d⟩ := hj x ⟨(neg_nonpos.mpr h.time.le).trans hx.1,hx.2⟩
  obtain ⟨j',d'⟩ := hj (-x) ⟨neg_le_neg hx.2,(neg_nonpos.mpr hx.1).trans h.time.le⟩
  have nx := (hasDerivAt_id' x).neg
  constructor
  · convert! (j.add (j'.comp x nx)).const_mul c using 1
    ring
  · convert! (d.sub (d'.comp x nx)).const_mul c using 1
    rw [h.symm x hx]
    ring

/-- Scalar form of Burns–Gerber Proposition 2.7. -/
theorem cap_passage (h : Crossing T k S R) (hj : ∀ x ∈ Icc (-T) T, Field k J D x) :
    J (-T) * D (-T) ≤ J T * D T := by
  have w := wronskian ((neg_nonpos.mpr h.time.le).trans h.time.le) h.sol hj
  rw [h.left, h.right, h.odd] at w
  have opp : D (-T) = -D T := by
    apply mul_left_cancel₀ (h.pos T ⟨h.time,le_rfl⟩).ne'
    linarith
  by_contra! hbad
  rw [opp] at hbad
  have hd : (J T + J (-T)) * (D T - D (-T)) < 0 := by rw [opp]; linarith
  have nz : J T + J (-T) ≠ 0 := left_ne_zero_of_mul (ne_of_lt hd)
  exact no_positive_end h (reflectSum h hj (J T + J (-T))) (by simp)
    (mul_self_pos.mpr nz) hd

theorem cap_invariant (h : Crossing T k S R) (hj : ∀ x ∈ Icc (-T) T, Field k J D x)
    (hin : 0 ≤ J (-T) * D (-T)) : 0 ≤ J T * D T := hin.trans (cap_passage h hj)

end Gases.BG
