module

public import Gases.AnalyticCompact
public import Gases.AnalyticScale
public import Gases.AnalyticVisits
public import Gases.Bridge

@[expose] public section
/-! Scale a genuine unit-speed geodesic and a genuine Jacobi field to
one of the compactness trials. The scale of the field is fixed at entry. -/
noncomputable section
attribute [local irreducible] Gases.Approx.geoLog
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface Trig Limit
open Cap (Path)
set_option maxHeartbeats 800000
variable {P F : Scalar} {p : Point} {q : Path} {t e ε δ a b : ℝ} {j : Index} {n : ℕ}
    {J D : Curve}

lemma arc_zero {k : Curve} (hc : Continuous k) (hab : a < b)
    (hj : ∀ τ ∈ Icc a b, BG.Field k J D τ)
    (hz : J a = 0) (hd : D a = 0) : J a * D a ≤ J b * D b := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn k (Icc a b))
  let G := fun z => (J z ^ 2 + D z ^ 2) * exp (-(1+B)*z)
  have he : G b ≤ G a := by
    refine BG.decr hab (g := fun z => (2*J z*D z + 2*D z*(-(k z*J z)) -
      (1+B)*(J z^2+D z^2))*exp (-(1+B)*z)) ?_ ?_
    · intro z hz
      convert! ((((hj z hz).1.fun_pow 2).add ((hj z hz).2.fun_pow 2)).fun_mul
        (((hasDerivAt_id' z).const_mul (-(1+B))).exp)) using 1
      norm_num; ring
    intro z hz
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
    have hb : |k z| ≤ B := by simpa [Real.norm_eq_abs] using! hB z (Ioo_subset_Icc_self hz)
    have h₁ : 2*J z*D z ≤ J z^2+D z^2 := by nlinarith [sq_nonneg (J z-D z)]
    have h₂ : |2*D z*(-(k z*J z))| ≤ B*(J z^2+D z^2) := by
      rw [show 2*D z*(-(k z*J z)) = (-k z)*(2*J z*D z) by ring,abs_mul,abs_neg]
      exact mul_le_mul hb (abs_le.mpr ⟨by nlinarith [sq_nonneg (J z+D z)],h₁⟩)
        (abs_nonneg _) ((abs_nonneg _).trans hb)
    linarith [(abs_le.mp h₂).2]
  simp only [G,hz,hd,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,zero_mul] at he ⊢
  have H := nonpos_of_mul_nonpos_left he (exp_pos _)
  nlinarith [sq_nonneg (J b + D b)]

lemma arc_cont (h : Smooth₂ F) (g : ∀ τ, Geodesic F q τ) :
    Continuous (curvatureAlong F q) := by
  have hx : Continuous q.x := continuous_iff_continuousAt.mpr (fun z => (g z).dx.continuousAt)
  have hy : Continuous q.y := continuous_iff_continuousAt.mpr (fun z => (g z).dy.continuousAt)
  exact (gaussian_continuous h).comp (hx.prodMk hy)

structure Segment (F : Scalar) (e : ℝ) (j : Index) (q : Path) (a b δ : ℝ) : Prop where
  length : a < b
  depth : δ ∈ Ioc (0:ℝ) 1
  span : ∀ x ∈ Icc a b, distanceSq e j q x ∈ Icc (1-δ) (1+δ*width e)
  start : distanceSq e j q a = 1+δ*width e
  finish : distanceSq e j q b = 1+δ*width e
  center : ∃ t ∈ Icc a b, distanceSq e j q t = 1-δ ∧ momentum F j q t = 0

def clock (a b x : ℝ) := a+(b-a)*x
lemma clock_zero : clock a b 0 = a := by simp [clock]
lemma clock_one : clock a b 1 = b := by simp [clock]

lemma clock_deriv (x : ℝ) : HasDerivAt (clock a b) (b-a) x := by
  simpa only [mul_one] using! (((hasDerivAt_id' x).const_mul (b-a)).const_add a)

lemma in_clock (h : a < b) {x : ℝ} (hx : x ∈ I) : clock a b x ∈ Icc a b := by
  unfold clock
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr h).le hx.1),
    by linarith [mul_le_of_le_one_right (sub_pos.mpr h).le hx.2]⟩

lemma to_clock (h : a < b) {t : ℝ} (ht : t ∈ Icc a b) : ∃ x ∈ I, clock a b x = t :=
  ⟨(t-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr h).le,
    (div_le_one (sub_pos.mpr h)).mpr (by linarith [ht.2])⟩,by
    rw [clock,mul_div_cancel₀ _ (sub_pos.mpr h).ne']; ring⟩

def strength (J D : Curve) (a b : ℝ) := √((J a)^2+((b-a)*D a)^2)

lemma strength_pos (h : a < b) (hn : J a ≠ 0 ∨ D a ≠ 0) : 0 < strength J D a b := by
  apply sqrt_pos.2
  rcases hn with l|r
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero l) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_ne_zero (mul_ne_zero (sub_pos.mpr h).ne' r))

lemma normalize (hp : 0 < strength J D a b) :
    (J a/strength J D a b)^2 + ((b-a)*D a/strength J D a b)^2 = 1 := by
  rw [div_pow,div_pow,← add_div,div_eq_one_iff_eq (by positivity)]
  exact (sq_sqrt (by positivity)).symm

lemma unscale {N : ℝ} (hp : 0 < N) (hab : a < b)
    (h : J a/N*((b-a)*D a/N) < J b/N*((b-a)*D b/N)) : J a*D a ≤ J b*D b := by
  have hm : (b-a)*(J a*D a) < (b-a)*(J b*D b) ↔ J a*D a < J b*D b :=
    mul_lt_mul_iff_right₀ (sub_pos.mpr hab)
  rw [div_mul_div_comm,div_mul_div_comm,div_lt_div_iff_of_pos_right (by positivity)] at h
  exact (hm.mp (by linarith)).le


theorem scaled_transfer (d : Data P t e) (hu : size e ≤ 1) (u : ErrorControl P t e n ε)
    (he : 0 < ε) (hε : ε ≤ 1/100)
    (strict : ∀ s : Trial (size e) (offset e) (width e) ε, s.J 0*s.D 0 < s.J 1*s.D 1)
    (g : ∀ τ, Geodesic (geoLog P t e n) q τ)
    (S : Segment (geoLog P t e n) e j q a b δ)
    (hj : ∀ τ ∈ Icc a b, BG.Field (curvatureAlong (geoLog P t e n) q) J D τ) :
    J a*D a ≤ J b*D b := by
  by_cases hn : J a ≠ 0 ∨ D a ≠ 0
  swap
  · push Not at hn
    exact arc_zero (arc_cont (geoLog_reg u.properties) g) S.length hj hn.1 hn.2
  let F := geoLog P t e n
  let p := fun x => locPath q (clock a b x)
  let N := strength J D a b
  let T := (b-a)*√δ
  let W := fun x => (rad e j (p x)-1)/δ
  let U := fun x => momentum F j q (clock a b x)/(δ*√δ)
  let L := fun x => F (p x).1 (p x).2
  let V := fun x => drift F j (p x) / δ^2
  let R := fun x => -lap F (p x).1 (p x).2 / δ
  let Y := fun x => J (clock a b x)/N
  let Z := fun x => (b-a)*D (clock a b x)/N
  have ha := size_pos d
  have hw := width_mem ha
  have hδ := S.depth.1
  have hp := Real.sqrt_pos.mpr hδ
  have hab := sub_pos.mpr S.length
  have hN : 0 < N := strength_pos S.length hn
  have hs (x : ℝ) (hx : x ∈ I) : rad e j (p x) ∈ Icc (1-δ) (1+δ*width e) :=
    S.span _ (in_clock S.length hx)
  have hz (x : ℝ) (hx : x ∈ I) : zone e j (p x) := (hs x hx).2.trans
    (add_le_add_right (mul_le_of_le_one_left hw.1.le S.depth.2) 1)
  have ws (x : ℝ) : rad e j (p x) = 1+δ*W x := by
    unfold W
    rw [mul_div_cancel₀ _ hδ.ne']; ring
  have span (x : ℝ) (hx : x ∈ I) : W x ∈ Icc (-1) (width e) :=
    ⟨(le_div_iff₀ hδ).mpr (by linarith only [(hs x hx).1]),
      (div_le_iff₀ hδ).mpr (by linarith only [(hs x hx).2])⟩
  have head : W 0 = width e := by
    change (distanceSq e j q (clock a b 0)-1)/δ = _
    rw [clock_zero,S.start,add_sub_cancel_left,mul_div_cancel_left₀ _ hδ.ne']
  have tail : W 1 = width e := by
    change (distanceSq e j q (clock a b 1)-1)/δ = _
    rw [clock_one,S.finish,add_sub_cancel_left,mul_div_cancel_left₀ _ hδ.ne']
  have middle : ∃ t ∈ I, W t = -1 ∧ U t = 0 := by
    obtain ⟨z,hz',hz₁,hz₂⟩ := S.center
    obtain ⟨x,hx,hx'⟩ := to_clock S.length hz'
    refine ⟨x,hx,?_,?_⟩
    · change (distanceSq e j q (clock a b x)-1)/δ = _
      rw [hx',hz₁,div_eq_iff hδ.ne']; ring
    change momentum (geoLog P t e n) j q (clock a b x)/(δ*√δ) = 0
    rw [hx',hz₂,zero_div]
  have hv (x : ℝ) (hx : x ∈ I) := scaled_drift d hu u he hε (hz x hx) hδ (ws x)
    (abs_le_one hw.2 (span x hx))
  have pos (x : ℝ) (_ : x ∈ I) :
      HasDerivAt W (T*speed (size e) (L x)*U x) x := by
    have H := radial_deriv (g (clock a b x)) j (size e)
    convert! (((H.comp x (clock_deriv x)).sub_const 1).div_const δ) using 1
    change T*speed (size e) (L x)*U x =
      (2*exp (-2*L x)*momentum F j q (clock a b x)/size e*(b-a))/δ
    unfold T speed U; field_simp
  have mom (x : ℝ) (_ : x ∈ I) : HasDerivAt U (T*V x) x := by
    have H := momentum_deriv (geoLog_reg u.properties) (g (clock a b x)) j
    convert! (H.comp x (clock_deriv x)).div_const (δ*√δ) using 1
    change T*V x = drift F j (p x)*(b-a)/(δ*√δ)
    unfold T V
    field_simp
    rw [sq_sqrt hδ.le,mul_comm]
  have jac (x : ℝ) (hx : x ∈ I) : HasDerivAt Y (Z x) x := by
    convert! (((hj _ (in_clock S.length hx)).1.comp x (clock_deriv x)).div_const N) using 1
    unfold Z; ring
  have resp (x : ℝ) (hx : x ∈ I) :
      HasDerivAt Z (-(T^2*exp (-2*L x)*R x*Y x)) x := by
    convert! ((((hj _ (in_clock S.length hx)).2.comp x (clock_deriv x)).const_mul
      (b-a)).div_const N) using 1
    change -(T^2*exp (-2*L x)*R x*Y x) =
      (b-a)*(-((-exp (-2*L x)*lap F (p x).1 (p x).2)*J (clock a b x))*(b-a))/N
    unfold T Y R
    rw [mul_pow,sq_sqrt hδ.le]
    field_simp
  have normal : (Y 0)^2+(Z 0)^2 = 1 := by
    unfold Y Z; rw [clock_zero]; exact normalize hN
  let s : Trial (size e) (offset e) (width e) ε :=
    ⟨δ,T,W,U,Y,Z,L,V,R,S.depth,mul_pos hab hp,span,head,tail,middle,
      (fun x hx => scaled_metric d u he (hz x hx) (ws x)),
      (fun x hx => (hv x hx).1),(fun x hx => (hv x hx).2),
      (fun x hx => scaled_curvature d u he (hz x hx) hδ (ws x) (abs_le_one hw.2 (span x hx))),
      pos,mom,jac,resp,normal⟩
  have H := strict s
  change Y 0*Z 0 < Y 1*Z 1 at H
  unfold Y Z at H
  rw [clock_zero,clock_one] at H
  exact unscale hN S.length H

end Gases.Approx.Grid

