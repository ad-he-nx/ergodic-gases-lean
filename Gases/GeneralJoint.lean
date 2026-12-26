module

public import Gases.General

@[expose] public section
/-! Joint measurability on the original energy surfaces. At an interval
collision, use the canonical outgoing lift before applying the continuous
unfolded flow. The square uses the relative lift and the center drift. -/
noncomputable section
namespace Gases.General
open Surface Dynamics Function Micro MeasureTheory

variable {F : ℝ → ℝ → ℝ} {I S : ℝ → State → State}

theorem interval_joint (d : Symmetric F) (g : Mech F wallK I) :
    Measurable (uncurry (intervalMotion d g)) := by
  have eq : uncurry (intervalMotion d g) = fun z : ℝ × intervalShell (V F) =>
      intervalEquiv d (wallClass (I z.1 (wallLift z.2.1))) := by
    funext z
    rcases z with ⟨t,x⟩
    change intervalEquiv d ((reflection_respects d g).flow t (wallClass (wallLift x.1))) =
      intervalEquiv d (wallClass (I t (wallLift x.1)))
    simp only [wallClass,Respects.flow_mk,proj_flow (deck_vector d _) g]
  have hw : Measurable wallLift := measurable_fst.prodMk (phaseArg_meas.comp measurable_snd)
  rw [eq]
  exact (intervalEquiv d).measurable.comp ((identify_meas _).comp
    ((proj_cont 1).measurable.comp (g.joint.measurable.comp
      (measurable_fst.prodMk (hw.comp (measurable_subtype_coe.comp measurable_snd))))))

local instance unitCirc : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem square_joint (d : Symmetric F) (g : Mech F pairK S) (Q : Momentum) :
    Measurable (uncurry (squareMotion d g Q)) := by
  let a (x : SquarePhase) := x.1.1 - offsetPair (squareLift x)
  have eq : uncurry (squareMotion d g Q) = fun z : ℝ × squareShell (U F) (cartesian Q) =>
      squareEquiv d (cartesian Q)
        (squareClass (S z.1 (squareLift z.2.1),drift Q z.1 + a z.2.1)) := by
    funext z
    rcases z with ⟨t,x⟩
    change squareEquiv d (cartesian Q) ((translation_respects d g Q).flow t
      (squareClass (squareLift x.1,a x.1))) =
      squareEquiv d (cartesian Q) (squareClass (S t (squareLift x.1),drift Q t + a x.1))
    simp only [squareClass,Respects.flow_mk,productAction,proj_flow (deck_vector d _) g]
  have ha : Measurable a := measurable_fst.fst.sub (offset_cont.measurable.comp squareLift_meas)
  have hd : Continuous (drift Q) := by
    apply continuous_pi
    intro i
    exact (show Continuous (fun x : ℝ => (x : UnitAddCircle)) from
      QuotientAddGroup.continuous_mk).comp (by fun_prop)
  have hx : Measurable (fun z : ℝ × squareShell (U F) (cartesian Q) => z.2.1) :=
    measurable_subtype_coe.comp measurable_snd
  rw [eq]
  exact (squareEquiv d (cartesian Q)).measurable.comp ((identify_meas _).comp
    (((proj_cont 2).measurable.comp
      (g.joint.measurable.comp (measurable_fst.prodMk (squareLift_meas.comp hx)))).prodMk
        ((hd.measurable.comp measurable_fst).add (ha.comp hx))))

end Gases.General
