module

public import Gases.Metric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
/-! The boundary locus is null for flat area and equivalent densities. -/
noncomputable section
namespace Gases.Surface
open Set Real MeasureTheory Pole

lemma fold_fiber (a : ℝ) : {x | arcsin (sin x) = a}.Countable := by
  let f := fun k : ℤ => 2 * (k:ℝ) * π + a
  let g := fun k : ℤ => (2 * (k:ℝ) + 1) * π - a
  apply ((countable_range f).union (countable_range g)).mono
  intro x hx
  have he : sin a = sin x := by
    rw [← (show arcsin (sin x) = a from hx),sin_arcsin (neg_one_le_sin _) (sin_le_one _)]
  obtain ⟨k,h|h⟩ := sin_eq_sin_iff.mp he
  · exact Or.inl ⟨k,h.symm⟩
  · exact Or.inr ⟨k,h.symm⟩

lemma circle_fiber (e x : ℝ) (he : e ≠ 0) : {y | radius e x y = 1/4}.Countable := by
  let r := √(1/4 - (localCoord e x)^2)
  apply ((fold_fiber (r*e)).union (fold_fiber ((-r)*e))).mono
  intro y hy
  have h : localCoord e y ^ 2 = 1/4 - localCoord e x ^ 2 := by
    change localCoord e x ^ 2 + localCoord e y ^ 2 = 1/4 at hy
    linarith
  have eq : |localCoord e y| = r := by rw [← sqrt_sq_eq_abs,h]
  rcases le_total 0 (localCoord e y) with l | l
  · rw [abs_of_nonneg l] at eq
    exact Or.inl ((div_eq_iff he).mp eq)
  · rw [abs_of_nonpos l] at eq
    exact Or.inr ((div_eq_iff he).mp (by unfold localCoord at eq; linarith))

theorem boundary_null {e : ℝ} (he : 0 < e) :
    ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure ℝ), radius e p.1 p.2 ≠ 1/4 := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (radius_cont e).measurable measurable_const).compl).mpr
  apply Filter.Eventually.of_forall
  intro x
  rw [ae_iff]
  simpa using! (circle_fiber e x he.ne').measure_zero (volume : Measure ℝ)

end Gases.Surface
