module

public import Gases.Models

public import Gases.PhysicalTheorem

@[expose] public section
/-! The center factor of the physical square. Its two positions are in units
of π, so the globally defined coordinate is their sum, not their mean.
The proof of its evolution only uses the lifted Hamilton equations. -/
noncomputable section
namespace Gases.CenterTheory
open Set Real Surface MeasureTheory Filter Dynamics Micro
open Mechanics (norm2 Plane polar polar_sq rH)
open Cap (Path)
open General (U)
open scoped ENNReal

variable {F : ℝ → ℝ → ℝ} {P : Momentum}

/-- Positions of the physical particles, together with the direction of
the relative momentum, in the Liouville disintegration. -/
abbrev ParamSpace := (Center × Center) × ℝ

def source : Measure ParamSpace := Dynamics.normalize (squareBase.prod angle)

instance : IsProbabilityMeasure source := by
  apply Dynamics.normalized
  rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, angle,
    Measure.restrict_apply_univ, volume_Ico, sub_zero]
  positivity

theorem source_positions : MeasurePreserving Prod.fst source squareBase := by
  refine ⟨measurable_fst,?_⟩
  have ha : angle univ ≠ 0 := by
    rw [angle, Measure.restrict_apply_univ, volume_Ico, sub_zero]
    positivity
  rw [source,normalize_map _ measurable_fst,Measure.map_fst_prod,
    normalize_smul _ ha (measure_ne_top _ _),Dynamics.normalize,measure_univ]
  simp

def pairPoint (F : ℝ → ℝ → ℝ) (P : Momentum) (z : ParamSpace) : Shell F P :=
  ⟨pairParam (cartesian P) (General.squareB F) z, by
    let m := polar (rH 1 (General.squareB F z.1) 0) z.2
    have H : norm2 m = General.squareB F z.1 := by
      rw [show m = _ from rfl, polar_sq,rH,zero_add,div_one,
        sq_sqrt (General.squareB_pos F z.1).le]
    refine ⟨total_combine (cartesian P) m,?_⟩
    change (norm2 (combine (cartesian P) m).1 + norm2 (combine (cartesian P) m).2)/2 +
      U_desc (U F) z.1 = _
    rw [kinetic_combine,H,General.squareB]
    ring⟩

lemma measurable_shell (h : Smooth₂ (U F)) (P : Momentum) :
    MeasurableSet (squareShell (U F) (cartesian P)) := by
  have hp : Measurable (fun z : SquarePhase => z.2.1 + z.2.2) :=
    measurable_snd.fst.add measurable_snd.snd
  have he : Measurable (fun z : SquarePhase =>
      (norm2 z.2.1 + norm2 z.2.2) / 2 + U_desc (U F) z.1) :=
    (((norm2_cont.measurable.comp measurable_snd.fst).add
      (norm2_cont.measurable.comp measurable_snd.snd)).div_const _).add
        ((U_desc_meas h).comp measurable_fst)
  exact (measurableSet_eq_fun hp measurable_const).inter
    (measurableSet_eq_fun he measurable_const)

theorem pairPoint_law (h : Smooth₂ (U F)) (P : Momentum) :
    MeasurePreserving (pairPoint F P) source (law F P) := by
  have hB : Measurable (General.squareB F) := (U_desc_meas h).neg
  have hm : Measurable (pairPoint F P) := (pairParam_meas hB _).subtype_mk
  refine ⟨hm,?_⟩
  rw [law,General.squareLaw,pairShell,sub_self,shell_zero _ _ (General.squareB_pos F),
    Measure.map_smul (hf := (assemble_meas (cartesian P)).aemeasurable),normalize_coeff _ zero_lt_one,
    Measure.map_map (assemble_meas _) (param_meas hB 1 0)]
  change source.map (pairPoint F P) =
    (Dynamics.normalize ((squareBase.prod angle).map
      (Subtype.val ∘ pairPoint F P))).comap Subtype.val
  rw [←normalize_map _ (measurable_subtype_coe.comp hm),
    ←Measure.map_map measurable_subtype_coe hm,
    (MeasurableEmbedding.subtype_coe (measurable_shell h P)).comap_map]
  rfl

theorem positions_law (h : Smooth₂ (U F)) (P : Momentum) :
    MeasurePreserving (fun z : Shell F P => z.1.1) (law F P) squareBase := by
  have H := pairPoint_law h P
  refine ⟨measurable_subtype_coe.fst,?_⟩
  rw [← H.map_eq,Measure.map_map measurable_subtype_coe.fst H.measurable]
  exact source_positions.map_eq

/-- The center coordinate on the physical torus, twice the local mean. -/
def sumPos (z : Shell F P) : Center := z.1.1.1 + z.1.1.2

lemma sumPos_meas : Measurable (sumPos (F:=F) (P:=P)) :=
  measurable_subtype_coe.fst.fst.add measurable_subtype_coe.fst.snd

theorem sumPos_law (h : Smooth₂ (U F)) (P : Momentum) :
    MeasurePreserving sumPos (law F P) haar := by
  have H : MeasurePreserving (fun z : Center × Center => z.1 + z.2) squareBase haar := by
    have m : Measurable (fun z : Center × Center => z.1 + z.2) :=
      measurable_fst.add measurable_snd
    refine ⟨m,Measure.ext_of_lintegral _ fun f hf => ?_⟩
    rw [lintegral_map hf m,squareBase,lintegral_prod (fun z : Center × Center => f (z.1 + z.2)) (hf.comp m).aemeasurable]
    simp only [lintegral_add_left_eq_self,lintegral_const,measure_univ,mul_one]
  exact H.comp (positions_law h P)

theorem probability (h : Smooth₂ (U F)) (P : Momentum) :
    IsProbabilityMeasure (law F P) := by
  have H := pairPoint_law h P
  rw [← H.map_eq]
  haveI := H.measurable.aemeasurable (μ := source)
  infer_instance

def translation (P : Momentum) (s : ℝ) (x : Center) :=
  drift P s + drift P s + x

private lemma sum_coordinate {x y : ℝ → ℝ} {b : ℝ}
    (h : ∀ s, HasDerivAt (fun v => x v + y v) b s) (s : ℝ) :
    x s + y s = b * s + (x 0 + y 0) := by
  have H (t : ℝ) : HasDerivAt (fun v => x v + y v - b * v) 0 t := by
    simpa using! (h t).sub ((hasDerivAt_id' t).const_mul b)
  have he := is_const_of_deriv_eq_zero (fun t => (H t).differentiableAt)
    (fun t => (H t).deriv) s 0
  linarith

lemma pair_translation {p q : Path} (h : ∀ s, PairMotion (U F) (cartesian P) p q s)
    (s : ℝ) :
    (particleView p q s).1.1 + (particleView p q s).1.2 =
      translation P s ((particleView p q 0).1.1 + (particleView p q 0).1.2) := by
  have x : p.x s + q.x s = P 0 * s + (p.x 0 + q.x 0) :=
    sum_coordinate (fun t => by
      rw [show P 0 = p.u t + q.u t from (congrArg Prod.fst (h t).momentum).symm]
      exact (h t).px.add (h t).qx) s
  have y : p.y s + q.y s = P 1 * s + (p.y 0 + q.y 0) :=
    sum_coordinate (fun t => by
      rw [show P 1 = p.v t + q.v t from (congrArg Prod.snd (h t).momentum).symm]
      exact (h t).py.add (h t).qy) s
  have H : projectRel (P 0*s,P 1*s) = drift P s + drift P s := by
    ext i
    fin_cases i <;> simp only [projectRel,drift,Pi.add_apply,←AddCircle.coe_add] <;>
      norm_num <;> congr 1 <;> ring
  simp only [particleView,translation,←project_add,←H,Prod.mk_add_mk,x,y]

/- A physical flow solving the lifted equations on the joint level. -/

variable {S : ℝ → Shell F P → Shell F P}

theorem Motion.factor (h : Motion F P S) (s : ℝ) (z : Shell F P) :
    sumPos (S s z) = translation P s (sumPos z) := by
  obtain ⟨p,q,H⟩ := h.particles z
  have e := pair_translation (p:=p) (q:=q) (fun t => (H t).1) s
  rw [(H s).2,(H 0).2,h.action.1] at e
  exact e

theorem motion_of_physical {I : ℝ → intervalShell (General.V F) → intervalShell (General.V F)}
    {A : ∀ Q : Momentum, ℝ → Shell F Q → Shell F Q} (h : General.Physical F I A) (Q : Momentum) :
    Motion F Q (A Q) :=
  ⟨h.square,h.square_action Q,h.square_measurable Q,h.square_invariant Q,h.particles Q⟩

end Gases.CenterTheory
