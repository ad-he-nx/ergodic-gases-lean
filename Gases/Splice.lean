module

public import Gases.Models

public import Gases.Profile
public import Gases.Jacobi
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
/-! A concrete smooth interpolation for Section 3.2. We use s = r²/ρ²
and a = ρ². The transition interval in s is [1+a/8, 1+a/4]. -/
noncomputable section
namespace Gases.Cap
open Real Set Filter Topology
open scoped ContDiff

def blend (a s : ℝ) := (1-cut a s)*h s + cut a s*(a*s/6)

variable {a s : ℝ}
lemma cut_smooth (ha : 0 < a) : ContDiff ℝ ∞ (cut a) := by
  exact smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div contDiff_const (fun _ => (by positivity : a/8 ≠ 0)))

lemma cut_mono (ha : 0 < a) : Monotone (cut a) :=
  fun x y hle => smoothTransition.monotone
    (div_le_div_of_nonneg_right (show x - (1+a/8) ≤ y - (1+a/8) by linarith) (by positivity))

lemma cut_l (ha : 0 < a) (hs : s ≤ 1+a/8) : cut a s = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hs) (by positivity))

lemma cut_r (ha : 0 < a) (hs : 1+a/4 ≤ s) : cut a s = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0 < a/8)).mpr (by linarith))

lemma slope_smooth (ha : 0 < a) (hs : -1 < s) : ContDiffAt ℝ ∞ (radialSlope a) s := by
  have hc := (cut_smooth ha).contDiffAt (x := s)
  have he : ContDiffAt ℝ ∞ (fun z : ℝ => -2/(1+z)^2) s :=
    contDiffAt_const.div ((contDiffAt_const.add contDiffAt_id).pow 2)
      (by change (1+s)^2 ≠ 0; exact (sq_pos_of_pos (by linarith : 0 < 1+s)).ne')
  rcases le_or_gt s 0 with l|r
  · apply he.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show s < 1+a/8 by linarith)] with z hz
    simp [radialSlope,cut_l ha (le_of_lt hz)]
  · have hd : ContDiffAt ℝ ∞ (fun z : ℝ => -1/(2*z)+a/12) s :=
      (contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
        (by change 2*s ≠ 0; positivity)).add contDiffAt_const
    exact ((contDiffAt_const.sub hc).mul he).add (hc.mul hd)

lemma radial_deriv (ha : 0 < a) (hs : -1 < s) :
    HasDerivAt (radial a) (radialSlope a s) s := by
  have hc : ContinuousOn (radialSlope a) (Ioi (-1)) :=
    fun x hx => (slope_smooth ha hx).continuousAt.continuousWithinAt
  have interval := ordConnected_Ioi.uIcc_subset
    (show 1+a/4 ∈ Ioi (-1:ℝ) from by change (-1:ℝ) < 1+a/4; linarith) (show s ∈ Ioi (-1:ℝ) from hs)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.mono interval).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi s hs) (slope_smooth ha hs).continuousAt).const_add _

theorem radial_smooth (ha : 0 < a) : ContDiffOn ℝ ∞ (radial a) (Ioi (-1)) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  have hs : ContDiffOn ℝ ∞ (radialSlope a) (Ioi (-1)) :=
    fun x hx => (slope_smooth ha hx).contDiffWithinAt
  exact ⟨fun x hx => (radial_deriv ha hx).differentiableAt.differentiableWithinAt,
    hs.congr (fun _ hx => (radial_deriv ha hx).deriv)⟩

lemma slope_inner (ha : 0 < a) (hs : s ≤ 1+a/8) :
    radialSlope a s = -2/(1+s)^2 := by simp [radialSlope,cut_l ha hs]

lemma slope_outer (ha : 0 < a) (hs : 1+a/4 ≤ s) :
    radialSlope a s = -1/(2*s)+a/12 := by simp [radialSlope,cut_r ha hs]

theorem radial_inner (ha : 0 < a) (hs : 0 ≤ s) (h₁ : s ≤ 1+a/8) :
    radial a s = phi (radial a 0 - 2) s := by
  rcases hs.eq_or_lt with he|hl
  · rw [← he]; norm_num [phi]
  let C := radial a 0 - 2
  have eq : ∀ z ∈ Icc 0 s, HasDerivAt (fun x => radial a x - phi C x) 0 z := by
    intro z hz
    have d := radial_deriv ha (show -1 < z by linarith [hz.1])
    rw [slope_inner ha (hz.2.trans h₁)] at d
    simpa using! d.sub (dphi C hz.1)
  obtain ⟨_,_,ez⟩ := BG.slope (g := fun _ => 0) hl eq
  have e := (div_eq_zero_iff.mp ez.symm).resolve_right (sub_pos.mpr hl).ne'
  simp only [C,phi] at e ⊢
  norm_num at e
  linarith

lemma outside_deriv (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (outside a) (-1/(2*s)+a/12) s := by
  have h := (hasDerivAt_id' s).const_mul a
  convert! ((((h.log (mul_pos ha hs).ne').const_mul (-1/2)).add_const (1/2*log 2)).add
    (h.div_const 12)) using 1
  field_simp

theorem radial_outer (ha : 0 < a) (hs : 1+a/4 ≤ s) : radial a s = outside a s := by
  have e : radial a (1+a/4) = outside a (1+a/4) := by simp [radial]
  rcases hs.eq_or_lt with he|hl
  · rw [← he]; exact e
  have eq : ∀ z ∈ Icc (1+a/4) s, HasDerivAt (fun x => radial a x - outside a x) 0 z := by
    intro z hz
    have d := radial_deriv ha (show -1 < z by linarith [hz.1])
    rw [slope_outer ha hz.1] at d
    simpa using! d.sub (outside_deriv ha (by linarith [hz.1] : 0 < z))
  obtain ⟨_,_,ez⟩ := BG.slope (g := fun _ => 0) hl eq
  have he := (div_eq_zero_iff.mp ez.symm).resolve_right (sub_pos.mpr hl).ne'
  linarith

lemma radial_identity (ha : 0 < a) (hs : 0 < s) :
    1 + 2*s*deriv (radial a) s = blend a s := by
  rw [(radial_deriv ha (show -1 < s by linarith)).deriv]
  unfold radialSlope blend h
  field_simp
  ring

end Gases.Cap
