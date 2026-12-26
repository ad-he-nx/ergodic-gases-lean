module

public import Gases.AnalyticInterpolation

@[expose] public section
/-! Full Fréchet second jets of the quotient and the conformal factor, on
every lift of both cap circles. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface
open scoped ContDiff
set_option maxHeartbeats 600000
variable {e t : ℝ} {p : Point} {j : Index} {P Q : Scalar}

def Match (f g : Point → ℝ) (p : Point) : Prop :=
  f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p ∧
  fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ g) p

private lemma nearby {F : Point → ℝ} (h : ContDiffAt ℝ ∞ F p) :
    ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ F z := by
  have H : ContDiffAt ℝ 1 F p := h.of_le (by simp)
  filter_upwards [H.eventually (by simp)] with z hz using hz.differentiableAt one_ne_zero

lemma match_of_factor {f g T B : Point → ℝ} (hg : ContDiffAt ℝ ∞ g p)
    (ht : ContDiffAt ℝ ∞ T p) (hb : ContDiffAt ℝ ∞ B p) (hz : T p = 0)
    (eq : (fun z => f z-g z) =ᶠ[𝓝 p] fun z => T z ^ 4 * B z) :
    Match f g p := by
  let U := fun z => T z * T z
  let V := fun z => U z * B z
  have hu : ContDiffAt ℝ ∞ U p := ht.mul ht
  have hv : ContDiffAt ℝ ∞ V p := hu.mul hb
  have hz₁ : U p = 0 := by simp [U,hz]
  have hz₂ : V p = 0 := by simp [V,hz₁]
  have du := hu.differentiableAt (by simp)
  have dv := hv.differentiableAt (by simp)
  have dt := ht.differentiableAt (by simp)
  have du₀ : fderiv ℝ U p = 0 := by simp [U,fderiv_fun_mul dt dt,hz]
  have dv₀ : fderiv ℝ V p = 0 := by
    simp [V,fderiv_fun_mul du (hb.differentiableAt (by simp)),hz₁,du₀]
  have e₁ : f =ᶠ[𝓝 p] fun z => g z + U z * V z := by
    filter_upwards [eq] with z h
    change f z - g z = T z ^ 4 * B z at h
    unfold V U
    linarith
  have e₂ : fderiv ℝ f =ᶠ[𝓝 p] fun z => fderiv ℝ g z +
      (U z • fderiv ℝ V z + V z • fderiv ℝ U z) := by
    filter_upwards [e₁.fderiv (𝕜 := ℝ),nearby hg,nearby hu,nearby hv] with z h dg du' dv'
    erw [h,fderiv_fun_add dg (du'.mul dv'),fderiv_fun_mul du' dv']
  refine ⟨by simpa [hz₁] using! e₁.eq_of_nhds,by simpa [hz₁,hz₂] using! e₂.eq_of_nhds,?_⟩
  have d₂u := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have d₂v := (hv.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have d₂g := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  erw [e₂.fderiv_eq,fderiv_fun_add d₂g ((du.smul d₂v).add (dv.smul d₂u)),
    fderiv_fun_add (du.smul d₂v) (dv.smul d₂u),fderiv_fun_smul du d₂v,
    fderiv_fun_smul dv d₂u,hz₁,hz₂,du₀,dv₀]
  apply ContinuousLinearMap.ext; intro z
  apply ContinuousLinearMap.ext; intro w
  simp

/-- The matching uses all directions in the tangent plane, including mixed
derivatives and the normal components. -/
theorem match_circles (d : Data P t e) (hq : Smooth₂ Q) (h : cos p.1 * cos p.2 < 0)
    (hr : radius e p.1 p.2 = 1/4) :
    Match (fun z => interpolate P t e Q z.1 z.2) (fun z => extend P t e z.1 z.2) p ∧
    Match (fun z => rebuild t (interpolate P t e Q) z.1 z.2) (fun z => A P t e z.1 z.2) p := by
  obtain ⟨j,hj⟩ := cover d h hr
  obtain ⟨B,hb,hf⟩ := error_factor d hq hj
  have ht : ContDiffAt ℝ ∞ (fun z => r j z - size e) p := by unfold r; fun_prop
  refine ⟨match_of_factor (extend_smooth d).contDiffAt ht hb (sub_eq_zero.mpr hj) hf,
    match_of_factor (A_smooth d).contDiffAt ht (H_smooth.contDiffAt.mul hb)
      (sub_eq_zero.mpr hj) ?_⟩
  filter_upwards [hf] with z hz
  change interpolate P t e Q z.1 z.2 - extend P t e z.1 z.2 = (r j z - size e)^4 * B z at hz
  rw [← rebuild_extend d]
  unfold rebuild change
  linear_combination H z.1 z.2 * hz

end Gases.Approx.Grid

