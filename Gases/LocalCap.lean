module

public import Gases.Models

public import Gases.Joined

@[expose] public section
/-! A complete local replacement on a disk with an exterior collar.
The chart is scaled by ε. Its closed cap has coordinate radius 1/2,
the transition is between 1 and 2, and the collar extends to 3. -/
noncomputable section
namespace Gases.Pole
open Real Set Filter Topology
open scoped ContDiff

variable {C L : ℝ → ℝ} {e x y t : ℝ}

lemma den_pos (ht : Param t) (he : e ∈ Ioo (0:ℝ) (π/8))
    (hr : 0 < r2 x y) (hu : r2 x y ≤ 9) : 0 < den t e x y := by
  have bounds : ∀ u : ℝ, u^2 ≤ 9 → 0 < cos (e*u) ∧ (u ≠ 0 → cos (e*u) < 1) := by
    intro u h
    have hu' : |u| ≤ 3 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    have hb : |e*u| < π/2 := by
      rw [abs_mul, abs_of_pos he.1]
      nlinarith [mul_le_mul_of_nonneg_left hu' he.1.le, he.2, pi_pos]
    refine ⟨cos_pos_of_mem_Ioo (abs_lt.mp hb),?_⟩
    intro hn
    have p := abs_pos.mpr (mul_ne_zero he.1.ne' hn)
    have h' := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos] : |e*u| ≤ π) p
    simpa only [cos_abs,cos_zero] using! h'
  unfold r2 at hr hu
  obtain ⟨xp,xl⟩ := bounds x (by nlinarith [sq_nonneg y])
  obtain ⟨yp,yl⟩ := bounds y (by nlinarith [sq_nonneg x])
  have hm : cos (e*x) * cos (e*y) < 1 := by
    by_cases h : x = 0
    · have h' : y ≠ 0 := by intro hy; simp [h,hy] at hr
      simpa [h] using! yl h'
    exact (mul_lt_mul_of_pos_right (xl h) yp).trans_le (by simpa using! cos_le_one (e*y))
  have hv : -cos (e*y) ∈ Icc (-1:ℝ) 1 :=
    ⟨neg_le_neg (cos_le_one _),by linarith⟩
  apply f_pos (cos_mem _) hv ht
  rw [mul_neg]; linarith

lemma den_smooth (t e : ℝ) : ContDiff ℝ ∞ (fun p : Point => den t e p.1 p.2) := by
  unfold den f b; fun_prop

lemma annulus_interp (hc : CosExp C) (hl : LogExp L) (he : e ≠ 0)
    (hr : 0 < r2 x y) (hp : 0 < den t e x y) :
    annulus C L t e x y = bare e x y + cutoff x y * (ext t e x y - bare e x y) := by
  unfold ext den
  rw [log_expansion hc hl t e x y he hr hp]
  unfold bare annulus correction
  ring

lemma annulus_smooth (hc : CosExp C) (hl : LogExp L) (he : e ≠ 0)
    (hr : 0 < r2 x y) (hp : 0 < den t e x y) :
    ContDiffAt ℝ ∞ (fun p : Point => annulus C L t e p.1 p.2) (x,y) := by
  have g : ContDiff ℝ ∞ (fun p : Point => r2 p.1 p.2) := by unfold r2; fun_prop
  have d := den_smooth t e
  have H : ContDiffAt ℝ ∞ (fun p : Point => e^2*r2 p.1 p.2/2) (x,y) :=
    (contDiffAt_const.mul g.contDiffAt).div_const _
  have B : ContDiffAt ℝ ∞ (fun p : Point => bare e p.1 p.2) (x,y) :=
    (contDiffAt_const.mul (H.log (by change e^2*r2 x y/2 ≠ 0; positivity))).add
      ((contDiffAt_const.mul g.contDiffAt).div_const _)
  have D : ContDiffAt ℝ ∞ (fun p : Point => ext t e p.1 p.2) (x,y) :=
    contDiffAt_const.mul (d.contDiffAt.log hp.ne')
  have U : ContDiffAt ℝ ∞ (fun p : Point => cutoff p.1 p.2) (x,y) :=
    smoothTransition.contDiffAt.comp _ ((g.contDiffAt.sub contDiffAt_const).div_const _)
  apply (B.add (U.mul (D.sub B))).congr_of_eventuallyEq
  filter_upwards [g.continuous.continuousAt.eventually (lt_mem_nhds hr),
    d.continuous.continuousAt.eventually (lt_mem_nhds hp)] with p hr' hp'
  exact annulus_interp hc hl he hr' hp'

lemma joined_smooth (ht : Param t) (hc : CosExp C) (hl : LogExp L)
    (he : e ∈ Ioo (0:ℝ) (1/2)) (he' : e < π/8) (hr : r2 x y ≤ 9) :
    ContDiffAt ℝ ∞ (fun p : Point => joined C L t e p.1 p.2) (x,y) := by
  rcases lt_or_ge (r2 x y) 1 with h|h
  · have H : ContDiffAt ℝ ∞ (fun p : Point => (e*p.1,e*p.2)) (x,y) := by fun_prop
    exact ((Cap.disk_smooth (radius_bounds he).1).contDiffAt.comp _ H).congr_of_eventuallyEq
      (near_core C L t he.1 h)
  · have p := zero_lt_one.trans_le h
    exact (annulus_smooth hc hl he.1.ne' p (den_pos ht ⟨he.1,he'⟩ p hr)).congr_of_eventuallyEq
      (near_outer C L t he (by linarith))

/-- Existence at every sufficiently small positive scale, for each t. -/
theorem local_replacement (ht : Param t) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P, Replacement t e P := by
  obtain ⟨C,hC,hc⟩ := cosine_remainder
  obtain ⟨L,hL,hl⟩ := log_remainder
  filter_upwards [joined_curvature hC hL t,joined_forces hC hc hL t,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),
    Ioo_mem_nhdsGT (by positivity : (0:ℝ) < π/8)] with e hK hF he he'
  refine ⟨joined C L t e,?_,?_,fun _ _ hr => joined_smooth ht hc hl he he'.2 hr,
    fun _ _ hr => joined_core C L t he.1 hr,?_,hK,
    fun x y hx => (hF x y hx).1,fun x y hx => (hF x y hx).2⟩
  · intro x y
    rw [joined,joined,(corr_symmetric hc he.1.ne' L t x y).1]
    simp [r2]
  · intro x y
    have hr : r2 x y = r2 y x := add_comm _ _
    rw [joined,joined,hr,corr_equal (C := C) hc he.1.ne' hr (f_reflect _ _ t)]
  intro x y hr
  have h := hr.1
  rw [joined_outer C L t he (by linarith : 1/2 < r2 x y)]
  exact outer_correction hc hl t he.1.ne' h (den_pos ht he' (by linarith) hr.2)

end Gases.Pole
