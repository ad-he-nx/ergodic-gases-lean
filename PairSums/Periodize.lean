module

public import PairSums.JetBase
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
/-! A periodic extension agreeing with a prescribed smooth germ. -/
noncomputable section
namespace PairSums

open Real Set Filter Metric Topology
open scoped ContDiff

namespace Extension

/-- Cut off in the cosine coordinate so that the angular chart is used
only in the region where the cosine is positive. -/
def cutoff : ContDiffBump (0 : ℝ) := ⟨1/2,3/4,by norm_num,by norm_num⟩

def extend (f : ℝ → ℝ) (x : ℝ) := cutoff (1-cos x) * f (arcsin (sin x))

lemma support {x : ℝ} (f : ℝ → ℝ) (hx : cos x ≤ 1/4) : extend f x = 0 := by
  have H : cutoff.rOut ≤ dist (1 - cos x) 0 := by
    rw [Real.dist_eq,sub_zero]
    change 3/4 ≤ |1-cos x|
    exact le_trans (by linarith : 3/4 ≤ 1-cos x) (le_abs_self _)
  rw [extend,cutoff.zero_of_le_dist H,zero_mul]

lemma agrees (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : extend f x = f x := by
  have hc : 1/2 ≤ cos x := by
    nlinarith [one_sub_sq_div_two_le_cos (x:=x), hx.1, hx.2]
  have hi : 1 - cos x ∈ closedBall (0:ℝ) cutoff.rIn := by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr (cos_le_one x))]
    change 1 - cos x ≤ 1/2
    linarith
  have he : arcsin (sin x) = x :=
    arcsin_sin (by linarith [two_le_pi,hx.1]) (by linarith [two_le_pi,hx.2])
  rw [extend,cutoff.one_of_mem_closedBall hi,he,one_mul]

lemma periodic (f : ℝ → ℝ) : Function.Periodic (extend f) (2*π) := by
  intro x
  simp only [extend,cos_add_two_pi,sin_add_two_pi]

lemma smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (extend f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hc : 0 < cos x
  · have hs : sin x ^ 2 < 1 := by linarith [sin_sq_add_cos_sq x,sq_pos_of_pos hc]
    have h₁ : sin x ≠ -1 := fun h => by rw [h] at hs; norm_num at hs
    have h₂ : sin x ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    have chart : ContDiffAt ℝ ∞ (fun z => arcsin (sin z)) x :=
      (contDiffAt_arcsin h₁ h₂).comp x contDiff_sin.contDiffAt
    have hb : ContDiff ℝ ∞ (fun z => cutoff (1 - cos z)) :=
      cutoff.contDiff.comp (contDiff_const.sub contDiff_cos)
    exact hb.contDiffAt.mul (hf.contDiffAt.comp x chart)
  · have hU : ∀ᶠ z : ℝ in 𝓝 x, cos z < 1/4 :=
      continuous_cos.continuousAt.eventually (gt_mem_nhds (by linarith))
    apply (contDiffAt_const (c:=(0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hU] with z hz
    exact support f hz.le

end Extension

/-- A smooth function on the line can be made periodic without changing
its values in a neighborhood of the origin. -/
theorem periodize {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Periodic g (2*Real.pi) ∧
      ∀ x ∈ Set.Ioo (-1:ℝ) 1, g x = f x :=
  ⟨Extension.extend f,Extension.smooth hf,Extension.periodic f,
    fun _ hx => Extension.agrees f (Ioo_subset_Icc_self hx)⟩

end PairSums

