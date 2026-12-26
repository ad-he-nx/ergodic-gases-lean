module

public import Gases.Models

public import Gases.LocalCap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section
/-! A global periodic conformal factor, formed by fitting the same cap at
every lift of the two poles. The folded coordinate need only be smooth
where the two cosines have opposite signs. -/
noncomputable section
namespace Gases.Surface
open Real Set Filter Topology Pole
open scoped ContDiff

variable {P : ℝ → ℝ → ℝ} {e x y t : ℝ}

theorem data_exists (ht : Param t) : ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P, Data P t e := by
  filter_upwards [local_replacement ht,Ioo_mem_nhdsGT (by positivity : (0:ℝ) < π/8)]
    with e h he
  obtain ⟨P,hP⟩ := h
  exact ⟨P,ht,he,hP⟩

lemma coord_cos (he : 0 < e) (x : ℝ) : cos (e * localCoord e x) = |cos x| := by
  rw [localCoord,mul_div_cancel₀ _ he.ne',cos_arcsin,← Real.cos_sq',sqrt_sq_eq_abs]

lemma coord_reg (h : cos x ≠ 0) (e : ℝ) : ContDiffAt ℝ ∞ (localCoord e) x := by
  have hn := sq_pos_of_ne_zero h
  have hs := sin_sq_add_cos_sq x
  have h₁ : sin x ≠ -1 := by intro hh; rw [hh] at hs; nlinarith
  have h₂ : sin x ≠ 1 := by intro hh; rw [hh] at hs; nlinarith
  exact ((contDiffAt_arcsin h₁ h₂).comp x contDiff_sin.contDiffAt).div_const e

lemma radius_cont (e : ℝ) : Continuous (fun p : Point => radius e p.1 p.2) := by
  unfold radius r2 localCoord; fun_prop

lemma product_cont : Continuous (fun p : Point => cos p.1 * cos p.2) := by fun_prop

lemma product_ne (d : Data P t e) (hr : radius e x y ≤ 4) : cos x * cos y ≠ 0 := by
  have f : ∀ z, localCoord e z ^2 ≤ 4 → cos z ≠ 0 := by
    intro z h
    have H := d.scale
    have bound : |localCoord e z| ≤ 2 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    have hu : |e*localCoord e z| < π/2 := by
      rw [abs_mul,abs_of_pos H.1]
      nlinarith [mul_le_mul_of_nonneg_left bound H.1.le, H.2,pi_pos]
    rw [← abs_pos,← coord_cos H.1]
    exact cos_pos_of_mem_Ioo (abs_lt.mp hu)
  unfold radius r2 at hr
  exact mul_ne_zero (f x (by nlinarith [sq_nonneg (localCoord e y)]))
    (f y (by nlinarith [sq_nonneg (localCoord e x)]))

lemma exterior_pos (h : ¬ (cos x*cos y < 0 ∧ radius e x y ≤ 4)) :
    -1 < cos x*cos y := by
  have h₁ := (prod_mem (cos_mem x) (cos_mem y)).1
  apply lt_of_le_of_ne h₁
  intro hh
  have sx : sin x = 0 := by
    nlinarith [cos_sq_add_sin_sq x, (cos2_mem y).2,sq_nonneg (cos x + cos y)]
  have sy : sin y = 0 := by
    nlinarith [cos_sq_add_sin_sq y, (cos2_mem x).2,sq_nonneg (cos x + cos y)]
  exact h ⟨by linarith, by norm_num [radius,r2,localCoord,sx,sy]⟩

lemma den_match (he : 0 < e) (h : cos x*cos y < 0) (t : ℝ) :
    den t e (localCoord e x) (localCoord e y) = f (cos x) (cos y) t := by
  rw [den,coord_cos he,coord_cos he]
  rcases mul_neg_iff.mp h with ⟨l,r⟩|⟨l,r⟩
  · rw [abs_of_pos l,abs_of_neg r,neg_neg]
  · rw [abs_of_neg l,abs_of_pos r]
    have hb : b (-cos x) (-cos y) = b (cos x) (cos y) := by unfold b;ring
    unfold f; rw [hb];ring

lemma inside_eq (d : Data P t e) (h : cos x*cos y < 0) (hr : radius e x y ≤ 9) :
    metricLog P t e x y = P (localCoord e x) (localCoord e y) := by
  rw [metricLog]
  split
  · rfl
  next hn =>
    have H : 4 ≤ radius e x y := (lt_of_not_ge (fun e => hn ⟨h,e⟩)).le
    rw [d.cap.collar _ _ ⟨H,hr⟩,Pole.ext,den_match d.scale.1 h]; rfl

lemma inside_near (d : Data P t e) (h : cos x*cos y < 0) (hr : radius e x y ≤ 4) :
    (fun p : Point => metricLog P t e p.1 p.2) =ᶠ[𝓝 (x,y)]
      (fun p => P (localCoord e p.1) (localCoord e p.2)) := by
  filter_upwards [product_cont.continuousAt.eventually (gt_mem_nhds h),
    (radius_cont e).continuousAt.eventually (gt_mem_nhds (show radius e x y < 9 by linarith))]
    with p hp hp' using inside_eq d hp hp'.le

lemma exterior_near (d : Data P t e) (h : ¬ (cos x*cos y < 0 ∧ radius e x y ≤ 4)) :
    (fun p : Point => metricLog P t e p.1 p.2) =ᶠ[𝓝 (x,y)]
      (fun p => extPhi p.1 p.2 t) := by
  rcases lt_or_ge 4 (radius e x y) with l | r
  · filter_upwards [(radius_cont e).continuousAt.eventually (lt_mem_nhds l)] with p hp
    exact if_neg (fun H => hp.not_ge H.2)
  · have pos : 0 < cos x*cos y := lt_of_le_of_ne (not_lt.mp (fun h₀ => h ⟨h₀,r⟩))
      (product_ne d r).symm
    filter_upwards [product_cont.continuousAt.eventually (lt_mem_nhds pos)] with p hp
    exact if_neg (fun H => hp.not_gt H.1)

theorem log_smooth (d : Data P t e) :
    ContDiff ℝ ∞ (fun p : Point => metricLog P t e p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x,y⟩
  by_cases h : cos x*cos y < 0 ∧ radius e x y ≤ 4
  · have hx := coord_reg (left_ne_zero_of_mul h.1.ne) e
    have hy := coord_reg (right_ne_zero_of_mul h.1.ne) e
    have H : ContDiffAt ℝ ∞ (fun p : Point => (localCoord e p.1,localCoord e p.2)) (x,y) :=
      (hx.comp (x,y) contDiffAt_fst).prodMk (hy.comp (x,y) contDiffAt_snd)
    have G := d.cap.smooth (localCoord e x) (localCoord e y)
      (show radius e x y ≤ 9 by linarith [h.2])
    have U : ContDiffAt ℝ ∞ (fun p : Point => P (localCoord e p.1) (localCoord e p.2)) (x,y) :=
      ContDiffAt.comp (g := fun z : Point => P z.1 z.2)
        (f := fun z : Point => (localCoord e z.1,localCoord e z.2)) (x,y) G H
    exact U.congr_of_eventuallyEq (inside_near d h.1 h.2)
  have he := f_pos (cos_mem x) (cos_mem y) d.param (exterior_pos h)
  have H : ContDiffAt ℝ ∞ (fun p : Point => f (cos p.1) (cos p.2) t) (x,y) := by
    unfold f b; fun_prop
  exact (contDiffAt_const.mul (H.log he.ne')).congr_of_eventuallyEq (exterior_near d h)

theorem A_smooth (d : Data P t e) : ContDiff ℝ ∞ (fun p : Point => A P t e p.1 p.2) :=
  (contDiff_const.mul (log_smooth d)).exp

theorem A_pos (P : ℝ → ℝ → ℝ) (t e x y : ℝ) : 0 < A P t e x y := exp_pos _

lemma A_exterior (d : Data P t e) (h : ¬ (cos x*cos y < 0 ∧ radius e x y ≤ 4)) :
    A P t e x y = 1/f (cos x) (cos y) t := by
  have he := f_pos (cos_mem x) (cos_mem y) d.param (exterior_pos h)
  rw [A,metricLog,if_neg h,extPhi,← mul_assoc,show (2:ℝ)*(-1/2) = -1 by norm_num,
    neg_one_mul,Real.exp_neg,Real.exp_log he, one_div]

lemma outside_A_near (d : Data P t e) (h : ¬ (cos x*cos y < 0 ∧ radius e x y ≤ 4)) :
    (fun p : Point => A P t e p.1 p.2) =ᶠ[𝓝 (x,y)]
      (fun p => 1/f (cos p.1) (cos p.2) t) := by
  rcases lt_or_ge 4 (radius e x y) with l | r
  · filter_upwards [(radius_cont e).continuousAt.eventually (lt_mem_nhds l)] with p hp
    exact A_exterior d (fun H => hp.not_ge H.2)
  · have pos : 0 < cos x*cos y := lt_of_le_of_ne (not_lt.mp (fun h₀ => h ⟨h₀,r⟩))
      (product_ne d r).symm
    filter_upwards [product_cont.continuousAt.eventually (lt_mem_nhds pos)] with p hp
    exact A_exterior d (fun H => hp.not_gt H.1)

lemma cap_even₂ (d : Data P t e) (x y : ℝ) : P x (-y) = P x y := by
  rw [d.cap.swap,d.cap.even,d.cap.swap]

lemma swap (d : Data P t e) (x y : ℝ) : A P t e x y = A P t e y x := by
  have H : radius e x y = radius e y x := add_comm _ _
  rw [A,A,metricLog,metricLog,H,d.cap.swap,mul_comm (cos x) (cos y),extPhi,extPhi,f_comm]

lemma reflect (d : Data P t e) (x y : ℝ) : A P t e (-x) y = A P t e x y := by
  simp [A,metricLog,radius,r2,localCoord,sin_neg,arcsin_neg,neg_div,d.cap.even,extPhi]

lemma reflect₂ (d : Data P t e) (x y : ℝ) : A P t e x (-y) = A P t e x y := by
  rw [swap d,reflect d,swap d]

lemma periodic (P : ℝ → ℝ → ℝ) (t e x y : ℝ) :
    A P t e (x+2*π) y = A P t e x y := by
  unfold A
  congr 2
  simp [metricLog,radius,localCoord,extPhi] <;> congr 1 <;> exact Subsingleton.elim _ _

lemma translate (d : Data P t e) (x y : ℝ) :
    A P t e (x+π) (y+π) = A P t e x y := by
  have hf : f (-cos x) (-cos y) t = f (cos x) (cos y) t := by
    have hb : b (-cos x) (-cos y) = b (cos x) (cos y) := by unfold b; ring
    unfold f; rw [hb];ring
  simp [A,metricLog,extPhi,radius,r2,localCoord,arcsin_neg,neg_div,
    d.cap.even,cap_even₂ d,hf]

end Gases.Surface
