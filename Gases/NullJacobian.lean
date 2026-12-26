module

public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
/-! A rank-two map cannot carry a positive outer-measure set to a null set.
The domain is arbitrary. Countable local linear approximations avoid any
measurability assumption on its subsets or on the derivative field. -/
noncomputable section
namespace Gases.NullProjection
open MeasureTheory Function Set Real Metric Filter Topology
open scoped NNReal ENNReal

abbrev Plane := ℝ × ℝ

lemma expansion (A : Plane →L[ℝ] Plane) :
    ∃ δ > (0:ℝ≥0), Injective A → ∀ (s : Set Plane) (f : Plane → Plane),
      ApproximatesLinearOn f A s δ → volume (f '' s) = 0 → volume s = 0 := by
  by_cases h : Injective A
  · have hn : A.det ≠ 0 := by
      change A.toLinearMap.det ≠ 0
      intro hz
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz (LinearMap.ker_eq_bot.mpr h)
    obtain ⟨m,hm,hm'⟩ := exists_between (Real.toNNReal_pos.mpr (abs_pos.mpr hn))
    have ht : (m : ℝ≥0∞) < ENNReal.ofReal |A.det| := ENNReal.coe_lt_coe.mpr hm'
    haveI : (volume : Measure Plane).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod.instIsAddHaarMeasure _ _
    obtain ⟨δ,hδ,hp⟩ :=
      ((mul_le_addHaar_image_of_lt_det volume A ht).and self_mem_nhdsWithin).exists
    refine ⟨δ,hp,fun _ s f ha hz => ?_⟩
    have H := hδ s f ha
    rw [hz,nonpos_iff_eq_zero,mul_eq_zero] at H
    exact H.resolve_left (ENNReal.coe_ne_zero.mpr hm.ne')
  · exact ⟨1,one_pos,fun hi => False.elim (h hi)⟩

theorem null_source {s : Set Plane} {f : Plane → Plane}
    (h : ∀ x ∈ s, DifferentiableAt ℝ f x ∧ Injective (fderiv ℝ f x))
    (hf : volume (f '' s) = 0) : volume s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  let δ (A : Plane →L[ℝ] Plane) := (expansion A).choose
  have H (A : Plane →L[ℝ] Plane) := (expansion A).choose_spec
  obtain ⟨t,A,_,ht,ha,hr⟩ :=
    exists_closed_cover_approximatesLinearOn_of_hasFDerivWithinAt f s (fderiv ℝ f)
      (fun x hx => (h x hx).1.hasFDerivAt.hasFDerivWithinAt) δ (fun A => (H A).1.ne')
  have hp (n : ℕ) : volume (s ∩ t n) = 0 := by
    obtain ⟨y,hy,he⟩ := hr hs n
    exact (H (A n)).2 (by rw [he]; exact (h y hy).2) _ _ (ha n)
      (measure_mono_null (image_mono inter_subset_left) hf)
  have he : s = ⋃ n, s ∩ t n := by
    rw [← inter_iUnion]
    exact (subset_inter Subset.rfl ht).antisymm inter_subset_left
  rw [he]
  exact measure_iUnion_null hp

end Gases.NullProjection
