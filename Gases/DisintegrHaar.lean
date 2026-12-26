module

public import Gases.Models

public import Gases.DisintegrWindow
public import Gases.FiberDisplacement

@[expose] public section
/-! The position map from the common cover to the two particle positions
takes normalized volume to the product Haar probability. Coordinates on each
physical square are expressed in units of π. -/
noncomputable section
namespace Gases.Micro
open MeasureTheory Real Set Function Dynamics Surface Mechanics Pole ODE Filter
open scoped ENNReal

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def squareAxis := (volume : Measure ℝ).restrict (Ico 0 (side 2))
def coverBase := (squareAxis.prod squareAxis).prod haar

instance squareAxis_finite : IsFiniteMeasure squareAxis :=
  isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
instance coverBase_finite : IsFiniteMeasure coverBase := by unfold coverBase; infer_instance
instance squareBase_prob : IsProbabilityMeasure squareBase := by unfold squareBase; infer_instance

lemma coverBase_pos : coverBase univ ≠ 0 := by
  have hp := second_side.out
  rw [coverBase,← univ_prod_univ,Measure.prod_prod,show haar univ = 1 from measure_univ,mul_one,
    ← univ_prod_univ,Measure.prod_prod,squareAxis,Measure.restrict_apply_univ,volume_Ico,sub_zero]
  positivity

def imagePos (z : Plane × Center) := positions (z.1,0) z.2

lemma imagePos_cont : Continuous imagePos := by
  have ho : Continuous (fun z : Plane × Center => offsetPair (z.1,0)) :=
    offset_cont.comp (continuous_fst.prodMk continuous_const)
  exact (continuous_snd.add ho).prodMk (continuous_snd.sub ho)

lemma imagePos_onto : Surjective imagePos := by
  intro b
  obtain ⟨p,a,h⟩ := positions_onto b
  exact ⟨(p.1,a),h⟩

lemma imagePos_add (p q : Plane × Center) :
    imagePos (p+q) = imagePos p + imagePos q := by
  have h : offsetPair (p.1+q.1,0) = offsetPair (p.1,0) + offsetPair (q.1,0) := by
    ext i
    simp only [offsetPair,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    split <;> rw [← AddCircle.coe_add] <;> congr 1 <;> ring
  simp only [imagePos,positions,Prod.fst_add,Prod.snd_add,h,Prod.mk_add_mk,Prod.mk.injEq]
  constructor <;> abel

lemma addCircle_turn (T x : ℝ) : ((x+T : ℝ) : AddCircle T) = x := by
  rw [AddCircle.coe_add]
  exact (congrArg (fun z : AddCircle T => (x : AddCircle T) + z)
    (AddCircle.coe_period T)).trans (add_zero _)

lemma imagePos_period_x (x y : ℝ) (s : Center) :
    imagePos ((x+side 2,y),s) = imagePos ((x,y),s) := by
  have h : proj 2 ((x+side 2,y),0) = proj 2 ((x,y),0) := by
    exact congrArg (fun z : AddCircle (side 2) =>
      ((z,(y : AddCircle (side 2))),((0 : ℝ) : AddCircle (2*π)))) (addCircle_turn _ _)
  rw [imagePos,imagePos,positions,positions,offset_compatible h]

lemma imagePos_period_y (x y : ℝ) (s : Center) :
    imagePos ((x,y+side 2),s) = imagePos ((x,y),s) := by
  have h : proj 2 ((x,y+side 2),0) = proj 2 ((x,y),0) := by
    exact congrArg (fun z : AddCircle (side 2) =>
      (((x : AddCircle (side 2)),z),((0 : ℝ) : AddCircle (2*π)))) (addCircle_turn _ _)
  rw [imagePos,imagePos,positions,positions,offset_compatible h]

lemma coverBase_integral {g : Plane × Center → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g p ∂coverBase) =
      ∫⁻ x, ∫⁻ y, ∫⁻ s, g ((x,y),s) ∂haar ∂squareAxis ∂squareAxis := by
  rw [coverBase,lintegral_prod _ hg.aemeasurable,lintegral_prod _
    (Measurable.lintegral_prod_right' hg).aemeasurable]

lemma image_invariant {f : Center × Center → ℝ≥0∞} (hf : Measurable f) (b : Center × Center) :
    (∫⁻ z, f (b+imagePos z) ∂coverBase) = ∫⁻ z, f (imagePos z) ∂coverBase := by
  obtain ⟨⟨⟨x₀,y₀⟩,s₀⟩,rfl⟩ := imagePos_onto b
  simp_rw [← imagePos_add]
  have hm := imagePos_cont.measurable
  rw [coverBase_integral (g := fun z => f (imagePos (((x₀,y₀),s₀)+z)))
      (hf.comp (hm.comp (measurable_const.add measurable_id))),
    coverBase_integral (g := fun z => f (imagePos z)) (hf.comp hm)]
  have hp := second_side.out
  let F (x y : ℝ) (s : Center) := f (imagePos ((x,y),s))
  have hs (x y) : (∫⁻ s, F x y (s₀+s) ∂haar) = ∫⁻ s, F x y s ∂haar :=
    lintegral_add_left_eq_self (F x y) s₀
  have hy (x) : (∫⁻ y, ∫⁻ s, F x (y₀+y) s ∂haar ∂squareAxis) =
      ∫⁻ y, ∫⁻ s, F x y s ∂haar ∂squareAxis := by
    apply periodic_translate hp (f := fun y => ∫⁻ s, F x y s ∂haar)
    intro y
    simp only [F,imagePos_period_y]
  change (∫⁻ x, ∫⁻ y, ∫⁻ s, F (x₀+x) (y₀+y) (s₀+s) ∂haar ∂squareAxis ∂squareAxis) = _
  simp_rw [hs,hy]
  apply periodic_translate hp (f := fun x => ∫⁻ y, ∫⁻ s, F x y s ∂haar ∂squareAxis)
  intro x
  simp only [F,imagePos_period_x]

theorem imagePos_haar {f : Center × Center → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (imagePos z) ∂coverBase) = coverBase univ * ∫⁻ b, f b ∂squareBase := by
  haveI : MeasurableAdd₂ (Center × Center) :=
    ⟨(measurable_fst.fst.add measurable_snd.fst).prodMk
      (measurable_fst.snd.add measurable_snd.snd)⟩
  haveI : squareBase.IsAddLeftInvariant :=
    ⟨fun p => ((measurePreserving_add_left haar p.1).prod
      (measurePreserving_add_left haar p.2)).map_eq⟩
  have hr (z) : (∫⁻ b, f (b + imagePos z) ∂squareBase) = ∫⁻ b, f b ∂squareBase := by
    simp_rw [add_comm _ (imagePos z)]
    exact lintegral_add_left_eq_self f (imagePos z)
  have he := lintegral_lintegral_swap (μ := squareBase) (ν := coverBase)
    (f := fun b z => f (b + imagePos z))
    (hf.comp (measurable_fst.add (imagePos_cont.measurable.comp measurable_snd))).aemeasurable
  simp_rw [image_invariant hf,hr] at he
  rw [lintegral_const,measure_univ,mul_one,lintegral_const,mul_comm _ (coverBase univ)] at he
  exact he

theorem cover_to_square :
    coverBase.map imagePos = coverBase univ • squareBase := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf imagePos_cont.measurable,lintegral_smul_measure,smul_eq_mul,
    imagePos_haar hf]

end Gases.Micro
