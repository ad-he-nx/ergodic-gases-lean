module

public import Gases.Models

public import Gases.FiberPolar

@[expose] public section
/-! Exact interval phase space. At a wall we select the outgoing
representative, including where both coordinates are at walls. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Dynamics Relation
open Mechanics (norm2 polar polar_sq)

lemma wallVel_inward (x u : ℝ) : inward (wallFold x) (wallVel x u) := by
  constructor
  · intro h
    have hc := (cos_le_one x).antisymm (arccos_eq_zero.mp h)
    have hs : sin x = 0 := by nlinarith [sin_sq_add_cos_sq x]
    simp [wallVel,hs,hc]
  · intro h
    have hc := (arccos_eq_pi.mp h).antisymm (neg_one_le_cos x)
    have hs : sin x = 0 := by nlinarith [sin_sq_add_cos_sq x]
    simp [wallVel,hs,hc]

lemma wallVel_id {x u : ℝ} (h : x ∈ Icc 0 π) (e : inward x u) : wallVel x u = u := by
  rcases h.1.eq_or_lt with a|a
  · subst x
    simp [wallVel,abs_of_nonneg (e.1 rfl)]
  rcases h.2.eq_or_lt with b|b
  · subst x
    simp [wallVel,abs_of_nonpos (e.2 rfl)]
  · rw [wallVel,if_pos (sin_pos_of_mem_Ioo ⟨a,b⟩)]

lemma cos_sin_iff {a b : ℝ} (hc : cos a = cos b) (hs : sin a = sin b) :
    (a : AddCircle (side 1)) = (b : AddCircle (side 1)) := by
  rw [show side 1 = 2*π by simp [side]]
  exact angle_unique zero_lt_one zero_lt_one (by simp [polar,hc,hs])

lemma wallVel_choice (x u : ℝ) :
    ((x : AddCircle (side 1)) = (wallFold x : AddCircle (side 1)) ∧ u = wallVel x u) ∨
    (((-x:ℝ) : AddCircle (side 1)) = (wallFold x : AddCircle (side 1)) ∧ -u = wallVel x u) := by
  have hc : cos (wallFold x) = cos x := cos_arccos (neg_one_le_cos x) (cos_le_one x)
  have he : sin (wallFold x) = |sin x| := by
    rw [wallFold,sin_arccos,show 1 - cos x^2 = sin x^2 by linarith [sin_sq_add_cos_sq x],
      sqrt_sq_eq_abs]
  rcases lt_trichotomy 0 (sin x) with h|h|h
  · exact Or.inl ⟨cos_sin_iff hc.symm (he.trans (abs_of_pos h)).symm,
      by rw [wallVel,if_pos h]⟩
  · rw [← h,abs_zero] at he
    have a := cos_sin_iff hc.symm (h.symm.trans he.symm)
    have b := cos_sin_iff ((cos_neg x).trans hc.symm) (show sin (-x) = sin (wallFold x) by
      rw [sin_neg,← h,neg_zero,he])
    have m : cos x = 1 ∨ cos x = -1 := by
      have hh := sin_sq_add_cos_sq x
      rw [← h] at hh
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : cos x^2 = (1:ℝ)^2)
    rcases m with m|m <;> rcases le_total 0 u with hu|hu <;>
      simp [a,b,wallVel,← h,m,abs_of_nonneg,abs_of_nonpos,hu]
  · exact Or.inr ⟨cos_sin_iff ((cos_neg x).trans hc.symm)
      ((sin_neg x).trans (he.trans (abs_of_neg h)).symm),
      by rw [wallVel,if_neg h.not_gt,if_pos h]⟩

variable {P : ℝ → ℝ → ℝ} {t e : ℝ}
def wallClass (p : State) := identify ReflectRel (proj 1 p)

lemma flip_x (p : State) : wallClass (mirrorX p) = wallClass p :=
  (Quotient.sound (s := EqvGen.setoid ReflectRel) (EqvGen.rel _ _ (.horizontal p))).symm
lemma flip_y (p : State) : wallClass (mirrorY p) = wallClass p :=
  (Quotient.sound (s := EqvGen.setoid ReflectRel) (EqvGen.rel _ _ (.vertical p))).symm

lemma align_interval (d : Data P t e) (p : State) :
    let F := metricLog P t e
    ∃ q : State, wallClass p = wallClass q ∧
      (q.1.1 : AddCircle (side 1)) = ((wallPhysical F p).1.1 : AddCircle (side 1)) ∧
      (q.1.2 : AddCircle (side 1)) = ((wallPhysical F p).1.2 : AddCircle (side 1)) ∧
      momentum F wallK q = (wallPhysical F p).2 := by
  let m := momentum (metricLog P t e) wallK
  have H (q : State) : m (mirrorX q) = (-(m q).1,(m q).2) := (reflected_momenta d _ q).1
  have K (q : State) : m (mirrorY q) = ((m q).1,-(m q).2) := (reflected_momenta d _ q).2
  rcases wallVel_choice p.1.1 (m p).1 with ⟨x,hx⟩|⟨x,hx⟩ <;>
    rcases wallVel_choice p.1.2 (m p).2 with ⟨y,hy⟩|⟨y,hy⟩
  · exact ⟨p,rfl,x,y,Prod.ext hx hy⟩
  · exact ⟨mirrorY p,(flip_y p).symm,x,y,(K p).trans (Prod.ext hx hy)⟩
  · exact ⟨mirrorX p,(flip_x p).symm,x,y,(H p).trans (Prod.ext hx hy)⟩
  · refine ⟨mirrorX (mirrorY p),((flip_x _).trans (flip_y _)).symm,x,y,?_⟩
    exact (H (mirrorY p)).trans (by rw [K]; exact Prod.ext hx hy)

def wallLift (z : Point × Point) : State := (z.1,phaseArg z.2)
def wallRestore (z : Point × Point) := wallClass (wallLift z)

lemma wallRestore_meas : Measurable wallRestore :=
  (identify_meas _).comp ((proj_cont 1).measurable.comp
    (measurable_fst.prodMk (phaseArg_meas.comp measurable_snd)))

lemma wallProject_right (d : Data P t e) (z : Point × Point)
    (hz : z ∈ intervalShell (V P t e)) : wallProject d (wallRestore z) = z := by
  obtain ⟨hx,hy,hu,hv,he⟩ := hz
  have H : norm2 z.2 = amplitude wallK (asMap (metricLog P t e) z.1)^2 := by
    rw [amplitude,div_pow,←exp_sq,show wallK^2 = 1/2 by
      exact sq_sqrt (by norm_num)]
    change _ = A P t e z.1.1 z.1.2 / _
    have := total_potential P t e z.1.1 z.1.2
    linarith
  have eq : momentum (metricLog P t e) wallK (wallLift z) = z.2 :=
    recover_polar _ H (div_pos (exp_pos _) wall_pos)
  rw [wallRestore,wallClass,wallProject_mk,wallPhysical,eq]
  simp only [wallLift,fold_id hx,fold_id hy,wallVel_id hx hu,wallVel_id hy hv]

lemma restore_wall (d : Data P t e) (p : State) :
    wallRestore (wallPhysical (metricLog P t e) p) = wallClass p := by
  let z := wallPhysical (metricLog P t e) p
  let F := metricLog P t e
  obtain ⟨q,hq,hx,hy,hm⟩ := align_interval d p
  have ha : (q.2 : AddCircle (2*π)) = (phaseArg z.2 : AddCircle (2*π)) := by
    have H : norm2 z.2 = amplitude wallK (asMap F q.1)^2 := by
      unfold z F
      rw [← hm,momentum,polar_sq]
    have pos := div_pos (exp_pos (asMap F q.1)) wall_pos
    exact angle_unique pos pos (hm.trans (recover_polar z.2 H pos).symm)
  have he : proj 1 q = proj 1 (wallLift z) := Prod.ext (Prod.ext hx hy) ha
  change wallClass (wallLift z) = _
  rw [hq]
  exact congrArg (identify ReflectRel) he.symm

lemma wallProject_left (d : Data P t e) (x : IntervalSpace) :
    wallRestore (wallProject d x) = x := by
  refine Quotient.inductionOn x (fun y => ?_)
  obtain ⟨p,rfl⟩ := proj_onto 1 y
  change wallRestore (wallProject d (identify ReflectRel (proj 1 p))) = _
  rw [wallProject_mk]
  exact restore_wall d p

lemma wallProject_mem (d : Data P t e) (x : IntervalSpace) :
    wallProject d x ∈ intervalShell (V P t e) := by
  refine Quotient.inductionOn x (fun y => ?_)
  obtain ⟨p,rfl⟩ := proj_onto 1 y
  change wallProject d (identify ReflectRel (proj 1 p)) ∈ _
  rw [wallProject_mk]
  let z := wallPhysical (metricLog P t e) p
  refine ⟨fold_range _,fold_range _,wallVel_inward _ _,wallVel_inward _ _,?_⟩
  obtain ⟨q,_,hx,hy,hm⟩ := align_interval d p
  have deck : Deck (fun q : State => asMap (metricLog P t e) q.1) :=
    ⟨fun z => log_x _ _ _ z.1,fun z => log_y _ _ _ z.1,fun z => by simp⟩
  have H := deck.compatible (show proj 1 q = proj 1 (z.1,q.2) from
    Prod.ext (Prod.ext hx hy) rfl)
  have he : norm2 z.2 = 2*A P t e z.1.1 z.1.2 := by
    change norm2 z.2 = 2*exp (2*asMap (metricLog P t e) z.1)
    rw [show z.2 = _ from hm.symm,momentum,polar_sq,amplitude,H,div_pow,exp_sq,
      show wallK^2 = 1/2 by exact sq_sqrt (by norm_num)]
    ring
  change norm2 z.2 / 2 + W z.1.1 + W z.1.2 + V P t e z.1.1 z.1.2 = 0
  linarith [total_potential P t e z.1.1 z.1.2]

theorem wallProject_injective (d : Data P t e) : Function.Injective (wallProject d) :=
  Function.LeftInverse.injective (wallProject_left d)

def intervalEquiv (d : Data P t e) : IntervalSpace ≃ᵐ intervalShell (V P t e) where
  toFun x := ⟨wallProject d x,wallProject_mem d x⟩
  invFun x := wallRestore x.1
  left_inv := wallProject_left d
  right_inv x := Subtype.ext (wallProject_right d x.1 x.2)
  measurable_toFun := (wallProject_measurable d).subtype_mk
  measurable_invFun := wallRestore_meas.comp measurable_subtype_coe

end Gases.Surface
