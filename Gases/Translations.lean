module

public import Gases.Factor

@[expose] public section
/-! The finite identifications from relative and center coordinates to
the square model. Center coordinates are in units of π throughout. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Dynamics

def dxπ : Point := (π,π)
def dyπ : Point := (π,-π)
def halfTurn (i : Fin 2) : Center :=
  fun j => if j = i then (((1:ℝ)/2 : ℝ) : UnitAddCircle) else 0
def shift (i : Fin 2) : Point := if i = 0 then dxπ else dyπ

variable {P F : ℝ → ℝ → ℝ} {e t : ℝ} {Φ : ℝ → State → State} {w : ℝ → ℝ}

lemma shift_period (d : Data P t e) (i : Fin 2) :
    Function.Periodic (asMap (metricLog P t e)) (shift i) := by
  have a : Function.Periodic (asMap (metricLog P t e)) dxπ := by
    intro z
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (Real.exp_injective (translate d z.1 z.2))
  unfold shift
  split
  · exact a
  · rw [show dyπ = dxπ + -py by ext <;> simp [dyπ,dxπ,py]; ring]
    exact a.add_period (log_y P t e).neg

inductive TranslateRel : (Bundle 2 × Center) → (Bundle 2 × Center) → Prop
  | step (p : State) (s : Center) (i : Fin 2) :
      TranslateRel (proj 2 p,s) (proj 2 (p+(shift i,(0:ℝ))),s + halfTurn i)

abbrev SquareSpace := Factor TranslateRel
def squareMeasure := factorVolume TranslateRel ((flat 2).prod haar)

lemma translation_respects (d : Data P t e) (g : CompleteFlow (vector (metricLog P t e) w) Φ)
    (Q : Momentum) : Respects TranslateRel (productAction (descend 2 Φ) Q) := by
  have D := deck_vector d w
  have a := action_descend D g 2
  constructor
  · intro x
    have eq : drift Q 0 = 0 := by ext i; simp [drift]
    simp [productAction,eq,a.start]
  · intro s r x
    have eq : drift Q (s+r) = drift Q s + drift Q r := by
      ext i
      simp only [drift,mul_add,add_div,AddCircle.coe_add,Pi.add_apply]
    simp only [productAction,eq,a.action,add_assoc]
  · intro s
    exact ((Dynamics.TorusAction.atTime a s).measurable.comp measurable_fst).prodMk
      ((measurable_const (a := drift Q s)).add measurable_snd)
  · intro s x y h
    cases h with
    | step p u i =>
      have per := vector_period (log_smooth d) w (shift_period d i)
      simp only [productAction,proj_flow D g,g.period per,← add_assoc]
      exact .step _ _ _

def offsetPair (p : State) : Center := fun i =>
  if i = 0 then (((p.1.1+p.1.2)/(4*π) : ℝ) : UnitAddCircle)
    else (((p.1.1-p.1.2)/(4*π) : ℝ) : UnitAddCircle)

def positions (p : State) (s : Center) := (s+offsetPair p,s-offsetPair p)

lemma twice_half (i : Fin 2) : halfTurn i + halfTurn i = 0 := by
  ext j
  simp only [halfTurn,Pi.add_apply,Pi.zero_apply]
  by_cases h : j = i
  · rw [if_pos h,← AddCircle.coe_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
    exact AddCircle.coe_period _
  · simp [h]

lemma offset_shift (p : State) (i : Fin 2) :
    offsetPair (p+(shift i,(0:ℝ))) = offsetPair p + halfTurn i := by
  have hp := Real.pi_ne_zero
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [offsetPair,shift,dxπ,dyπ,halfTurn,-QuotientAddGroup.mk_add,← AddCircle.coe_add] <;>
    congr 1 <;> field_simp <;> ring

lemma shift_positions (p : State) (s : Center) (i : Fin 2) :
    positions (p+(shift i,(0:ℝ))) (s+halfTurn i) = positions p s := by
  rw [positions,positions,offset_shift]
  have h := twice_half i
  apply Prod.ext
  · dsimp only
    rw [add_add_add_comm,h,add_zero]
  · dsimp only
    abel

end Gases.Surface
