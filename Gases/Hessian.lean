module

public import Gases.Bridge
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
/-! First and second Cartesian derivatives along a path. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole
open Cap (Path)
open scoped ContDiff

def asMap (F : ℝ → ℝ → ℝ) (p : Point) := F p.1 p.2
def e₁ : Point := (1,0)
def e₂ : Point := (0,1)

variable {F : ℝ → ℝ → ℝ} {x y t : ℝ} {q : Path}
lemma differential_X (h : Smooth₂ F) :
    asMap (gradX F) = fun p => fderiv ℝ (asMap F) p e₁ := by
  funext p
  have H : DifferentiableAt ℝ (asMap F) p := h.differentiable (by simp) p
  exact (H.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

lemma differential_Y (h : Smooth₂ F) :
    asMap (gradY F) = fun p => fderiv ℝ (asMap F) p e₂ := by
  funext p
  have H : DifferentiableAt ℝ (asMap F) p := h.differentiable (by simp) p
  exact (H.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

lemma second_reg (h : Smooth₂ F) : ContDiff ℝ ∞ (fderiv ℝ (asMap F)) :=
  (show ContDiff ℝ ∞ (asMap F) from h).fderiv_right (by simp)

lemma smooth_X (h : Smooth₂ F) : Smooth₂ (gradX F) := by
  change ContDiff ℝ ∞ (asMap (gradX F))
  rw [differential_X h]
  exact (second_reg h).clm_apply contDiff_const

lemma smooth_Y (h : Smooth₂ F) : Smooth₂ (gradY F) := by
  change ContDiff ℝ ∞ (asMap (gradY F))
  rw [differential_Y h]
  exact (second_reg h).clm_apply contDiff_const

lemma hessian_apply (h : Smooth₂ F) (v w p : Point) :
    fderiv ℝ (fun z => fderiv ℝ (asMap F) z v) p w =
      fderiv ℝ (fderiv ℝ (asMap F)) p w v := by
  have H := (second_reg h).differentiable (by simp) p
  rw [fderiv_clm_apply H (differentiableAt_const v)]
  simp

lemma mixed (h : Smooth₂ F) (x y : ℝ) :
    gradX (gradY F) x y = gradY (gradX F) x y := by
  let p := (x,y)
  have hc : ContDiffAt ℝ 2 (asMap F) p := h.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hs := hc.isSymmSndFDerivAt (by simp)
  change asMap (gradX (gradY F)) p = asMap (gradY (gradX F)) p
  simp only [differential_X (smooth_Y h),differential_Y (smooth_X h),differential_X h,
    differential_Y h,hessian_apply h]
  exact hs e₁ e₂

lemma chain_xy (h : Smooth₂ F) (hx : HasDerivAt q.x (q.u t) t)
    (hy : HasDerivAt q.y (q.v t) t) :
    HasDerivAt (fun z => F (q.x z) (q.y z)) (along F q t) t := by
  let p := (q.x t,q.y t)
  have H : DifferentiableAt ℝ (asMap F) p := h.differentiable (by simp) p
  have hD := H.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hy)
  have he : (q.u t,q.v t) = q.u t • e₁ + q.v t • e₂ := by ext <;> simp [e₁,e₂]
  have eq : along F q t = fderiv ℝ (asMap F) p (q.u t,q.v t) := by
    change asMap (gradX F) p * q.u t + asMap (gradY F) p * q.v t = _
    rw [differential_X h,differential_Y h,he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  rw [eq]
  exact hD

end Gases.Surface
