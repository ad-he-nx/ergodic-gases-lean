module

public import Gases.Control

@[expose] public section
/-! Null sets under partial Lipschitz maps. We use outer measures so
the relation need not have a specified measurable selector. -/
noncomputable section
namespace Gases.AC
open MeasureTheory Set Real Topology Filter Surface
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

lemma lipschitz_null {f : E → E} {s : Set E} {K : ℝ} (hk : 0 < K) (hs : μ s = 0)
    (hf : ∀ a ∈ s, ∀ b ∈ s, ‖f a-f b‖ ≤ K * ‖a-b‖) : μ (f '' s) = 0 := by
  have H := addHaar_image_le_mul_of_det_lt μ (0 : E →L[ℝ] E) (m := 1) (by simp [ContinuousLinearMap.det,LinearMap.det_zero,zero_pow (Module.finrank_pos (R := ℝ) (M := E)).ne'])
  obtain ⟨δ,hδ,hd⟩ := (H.and (self_mem_nhdsWithin (a := (0:ℝ≥0))
    (s := Ioi 0))).exists
  have dp : 0 < (δ:ℝ) := by exact_mod_cast (show 0 < δ from hd)
  let r : ℝ := δ/K
  have hr : 0 < r := div_pos dp hk
  let g := fun x => r • f x
  have hm : ApproximatesLinearOn g (0 : E →L[ℝ] E) s δ := by
    intro x hx y hy
    simp only [g,ContinuousLinearMap.zero_apply,sub_zero,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (hf x hx y hy) hr.le).trans_eq
      (by rw [← mul_assoc,show r*K = δ from div_mul_cancel₀ _ hk.ne'])
  have Z : μ (g '' s) = 0 := le_antisymm ((hδ _ _ hm).trans_eq (by rw [hs,mul_zero])) bot_le
  have d : Differentiable ℝ (fun x : E => r⁻¹ • x) := differentiable_id.const_smul _
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ d.differentiableOn Z)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨g x,⟨x,hx,rfl⟩,inv_smul_smul₀ hr.ne' _⟩

lemma relation_null {ι : Type*} (D : Set ι) (f g : ι → E) {K : ℝ}
    (hk : 0 < K) (h : μ (f '' D) = 0)
    (hl : ∀ i ∈ D, ∀ j ∈ D, ‖g i - g j‖ ≤ K * ‖f i - f j‖) :
    μ (g '' D) = 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hι|hι
  · simp [Set.image_eq_empty.mpr (eq_empty_of_isEmpty D)]
  let F := g ∘ Function.invFunOn f D
  have inv (x) (hx : x ∈ f '' D) := Function.invFunOn_pos hx
  have l : ∀ a ∈ f '' D, ∀ b ∈ f '' D, ‖F a-F b‖ ≤ K * ‖a-b‖ := by
    intro a ha b hb
    simpa only [(inv _ ha).2,(inv _ hb).2,F,Function.comp_apply] using!
      hl _ (inv _ ha).1 _ (inv _ hb).1
  apply measure_mono_null _ (lipschitz_null μ hk h l)
  rintro _ ⟨i,hi,rfl⟩
  have ht := mem_image_of_mem f hi
  refine ⟨f i,ht,?_⟩
  have he := hl _ (inv _ ht).1 i hi
  rw [(inv _ ht).2,sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at he
  exact he

abbrev planeVol : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
abbrev slabVol := spaceVol.prod planeVol

end Gases.AC
