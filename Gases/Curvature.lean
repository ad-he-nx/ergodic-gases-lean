module

public import Gases.Metric
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
/-! Identification of the curvature locus on the full periodic lift. -/
noncomputable section
namespace Gases.Surface
open Set Real Filter Topology Pole
variable {P : ℝ → ℝ → ℝ} {e x y t : ℝ}

lemma coord_deriv (e : ℝ) (hc : cos x ≠ 0) :
    HasDerivAt (localCoord e) ((cos x / |cos x|)/e) x := by
  have hn := sq_pos_of_ne_zero hc
  have hs := sin_sq_add_cos_sq x
  have h₁ : sin x ≠ -1 := by intro hh; rw [hh] at hs; nlinarith
  have h₂ : sin x ≠ 1 := by intro hh; rw [hh] at hs; nlinarith
  convert! ((hasDerivAt_arcsin h₁ h₂).comp x (hasDerivAt_sin x)).div_const e using 1
  rw [← cos_sq',sqrt_sq_eq_abs]
  ring

lemma affine_near {f : ℝ → ℝ} {c : ℝ} (h : ∀ᶠ z in 𝓝 x, HasDerivAt f c z) :
    f =ᶠ[𝓝 x] fun z => c*z+(f x-c*x) := by
  obtain ⟨l,r,⟨h₁,h₂⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhds h₁ h₂] with z hz
  rcases lt_trichotomy z x with lt|eq|gt
  · obtain ⟨_,_,e⟩ := BG.slope (g := fun _ => c) lt
      (fun t ht => hsub (show t ∈ Ioo l r from ⟨hz.1.trans_le ht.1,ht.2.trans_lt h₂⟩))
    linarith [(eq_div_iff (sub_pos.mpr lt).ne').mp e]
  · rw [eq]; ring
  · obtain ⟨_,_,e⟩ := BG.slope (g := fun _ => c) gt
      (fun t ht => hsub (show t ∈ Ioo l r from ⟨h₁.trans_le ht.1,ht.2.trans_lt hz.2⟩))
    linarith [(eq_div_iff (sub_pos.mpr gt).ne').mp e]

lemma folded_affine (e : ℝ) (hc : cos x ≠ 0) :
    ∃ c b : ℝ, c^2 = (e⁻¹)^2 ∧ localCoord e =ᶠ[𝓝 x] fun z => c*z+b := by
  rcases lt_or_gt_of_ne hc with h|h
  · refine ⟨-1/e,_,by ring,affine_near ?_⟩
    filter_upwards [continuous_cos.continuousAt.eventually (gt_mem_nhds h)] with z hz
    have d := coord_deriv e hz.ne
    rw [abs_of_neg hz,div_neg,div_self hz.ne] at d
    exact d
  · refine ⟨1/e,_,by ring,affine_near ?_⟩
    filter_upwards [continuous_cos.continuousAt.eventually (lt_mem_nhds h)] with z hz
    have d := coord_deriv e hz.ne'
    rw [abs_of_pos hz,div_self hz.ne'] at d
    exact d

lemma fold_second (e : ℝ) (hc : cos x ≠ 0) (f : ℝ → ℝ) :
    deriv (deriv (fun z => f (localCoord e z))) x =
      (e⁻¹)^2 * deriv (deriv f) (localCoord e x) := by
  obtain ⟨c,b,eq,h⟩ := folded_affine e hc
  have H : (fun z => f (localCoord e z)) =ᶠ[𝓝 x] fun z => f (c*z+b) :=
    h.mono (fun _ hz => congrArg f hz)
  rw [H.deriv.deriv_eq,deriv2_scale (fun z => f (z+b)) c x,eq,h.eq_of_nhds]
  rw [show deriv (fun z => f (z+b)) = fun z => deriv f (z+b) from
    funext (fun z => deriv_comp_add_const f b z),deriv_comp_add_const]

lemma gaussian_fold (d : Data P t e) (h : cos x*cos y < 0 ∧ radius e x y ≤ 4) :
    gaussian (metricLog P t e) x y =
      (e⁻¹)^2 * gaussian P (localCoord e x) (localCoord e y) := by
  have hv := inside_near d h.1 h.2
  rw [gaussian_congr (f := metricLog P t e)
    (g := fun u v => P (localCoord e u) (localCoord e v)) hv]
  unfold gaussian lap
  rw [fold_second e (left_ne_zero_of_mul h.1.ne) (fun u => P u (localCoord e y)),
      fold_second e (right_ne_zero_of_mul h.1.ne) (fun v => P (localCoord e x) v)]
  ring

theorem curvature_locus (d : Data P t e) (x y : ℝ) :
    0 ≤ gaussian (metricLog P t e) x y ↔ cos x*cos y < 0 ∧ radius e x y ≤ 1/4 := by
  by_cases h : cos x*cos y < 0 ∧ radius e x y ≤ 4
  · rw [gaussian_fold d h,mul_nonneg_iff_of_pos_left (sq_pos_of_pos (inv_pos.mpr d.scale.1)),
      d.cap.curvature _ _ h.2]
    exact ⟨fun hle => ⟨h.1,hle⟩,fun hle => hle.2⟩
  rw [gaussian_congr (f := metricLog P t e) (g := fun u v => extPhi u v t) (exterior_near d h)]
  exact iff_of_false (exterior_curvature d.param (exterior_pos h)).not_ge
    (fun p => h ⟨p.1,by linarith [p.2]⟩)

theorem exact_core (d : Data P t e) (hp : cos x*cos y < 0) (hr : radius e x y ≤ 1) :
    metricLog P t e x y = Cap.disk (e^2/4) (arcsin (sin x)) (arcsin (sin y)) := by
  rw [inside_eq d hp (by linarith),d.cap.center _ _ hr, localCoord,localCoord,
    mul_div_cancel₀ _ d.scale.1.ne',mul_div_cancel₀ _ d.scale.1.ne']

end Gases.Surface
