module

public import Gases.Models

public import Gases.Mechanics
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
/-! Polar disintegration of planar Lebesgue measure using the kinetic
energy minus an arbitrary position-dependent offset as the radial coordinate.
All identities hold for nonnegative measurable tests with no integrability
hypotheses. The angle uses the same half-open interval as the torus cover. -/
noncomputable section
namespace Gases.Micro
open Real MeasureTheory Set Mechanics
open scoped ENNReal

lemma angle_shift (f : ℝ → ℝ≥0∞) :
    (∫⁻ θ in Ioo (-π) π, f (θ+π)) = ∫⁻ θ, f θ ∂angle := by
  have he : (fun θ : ℝ => θ+π) '' Ioo (-π) π = Ioo 0 (2*π) := by
    ext x
    constructor
    · rintro ⟨y,⟨a,b⟩,rfl⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨a,b⟩
      exact ⟨x-π,⟨by linarith,by linarith⟩,sub_add_cancel _ _⟩
  rw [(measurePreserving_add_right volume π).setLIntegral_comp_emb
    (MeasurableEquiv.addRight π).measurableEmbedding f,he,angle,Measure.restrict_congr_set
      (Ioo_ae_eq_Ico (a := 0) (b := 2*π) (μ := volume))]

lemma polar_disintegration {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p) = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * ∫⁻ θ, f (polar r θ) ∂angle := by
  haveI : (volume : Measure Plane).IsNegInvariant := by
    have m := Measure.measurePreserving_neg (volume : Measure ℝ)
    exact ⟨(m.prod m).map_eq⟩
  rw [← lintegral_neg_eq_self f,← lintegral_comp_polarCoord_symm,polarCoord_target,
    Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  refine lintegral_congr fun r => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← angle_shift (fun θ => ENNReal.ofReal r * f (polar r θ))]
  simp only [polarCoord_symm_apply,polar,cos_add_pi,sin_add_pi,smul_eq_mul,Prod.neg_mk,mul_neg]

lemma radial {c : ℝ} (hc : 0 < c) (A : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * f r) =
    ∫⁻ E in Ioi (-A), coeff c * f (rH c A E) := by
  let g (r : ℝ) := c*r^2-A
  have hm : MonotoneOn g (Ioi 0) := by
    intro x hx y _ hxy
    exact sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hx) hxy 2) hc.le) le_rfl
  have im : g '' Ioi 0 = Ioi (-A) := by
    ext E
    constructor
    · rintro ⟨r,hr,rfl⟩
      change -A < c*r^2-A
      have h := mul_pos hc (sq_pos_of_pos (show 0 < r from hr))
      linarith
    · intro he
      have hp : 0 < (E+A)/c := div_pos (by linarith [show -A < E from he]) hc
      refine ⟨rH c A E,sqrt_pos.mpr hp,?_⟩
      unfold g
      rw [rH,sq_sqrt hp.le,mul_div_cancel₀ _ hc.ne',add_sub_cancel_right]
  have hd (r : ℝ) (_ : r ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt g (2*c*r) (Ioi 0) r := by
    apply HasDerivAt.hasDerivWithinAt
    convert! (((hasDerivAt_id' r).fun_pow 2).const_mul c).sub_const A using 1
    norm_num
    ring
  rw [← im,lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hd hm]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have h : 0 < r := hr
  have eq : rH c A (g r) = r := by
    unfold g
    rw [rH,sub_add_cancel,mul_div_cancel_left₀ _ hc.ne',sqrt_sq h.le]
  have coef : ENNReal.ofReal (2*c*r) * coeff c = ENNReal.ofReal r := by
    rw [coeff,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  dsimp only
  rw [eq,← mul_assoc,coef]

theorem disintegrate_momentum {c : ℝ} (hc : 0 < c) (A : ℝ) {f : Plane → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p, f p) =
      ∫⁻ E in Ioi (-A), coeff c * ∫⁻ θ, f (polar (rH c A E) θ) ∂angle :=
  (polar_disintegration hf).trans (radial hc A (fun r => ∫⁻ θ, f (polar r θ) ∂angle))

end Gases.Micro
