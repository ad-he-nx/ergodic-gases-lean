module

public import Gases.Factor

@[expose] public section
/-! The two reflection symmetries act on positions and the corresponding
momentum components. The quotient is defined on the entire lifted bundle. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Dynamics

def mirrorX (p : State) : State := ((-p.1.1,p.1.2),π-p.2)
def mirrorY (p : State) : State := ((p.1.1,-p.1.2),-p.2)

variable {P F : ℝ → ℝ → ℝ} {e t : ℝ} {Φ : ℝ → State → State} {w : ℝ → ℝ}

lemma log_evenX (d : Data P t e) (x y : ℝ) :
    metricLog P t e (-x) y = metricLog P t e x y :=
  mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (Real.exp_injective (reflect d x y))

lemma log_evenY (d : Data P t e) (x y : ℝ) :
    metricLog P t e x (-y) = metricLog P t e x y :=
  mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (Real.exp_injective (reflect₂ d x y))

lemma mirrorX_action (h : ∀ x y, F (-x) y = F x y) (g : CompleteFlow (vector F w) Φ)
    (s : ℝ) (p : State) : Φ s (mirrorX p) = mirrorX (Φ s p) := by
  have hx (x y : ℝ) : gradX F (-x) y = -gradX F x y := by
    have H := deriv_comp_neg (fun r => F r y) x
    simp only [h] at H
    exact (neg_eq_iff_eq_neg.mp H.symm)
  have hy (x y : ℝ) : gradY F (-x) y = gradY F x y := by simp only [gradY,h]
  let γ := fun r => mirrorX (Φ r p)
  have H (r : ℝ) : HasDerivAt γ (vector F w (γ r)) r := by
    obtain ⟨x,y,a⟩ := coordinates (g.motion p r)
    convert! ((x.neg.prodMk y).prodMk (a.const_sub π)) using 1
    simp only [γ,mirrorX,vector,turn,asMap,h,hx,hy,cos_pi_sub,sin_pi_sub,Prod.mk.injEq]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> first | trivial | ring
  simpa only [γ,g.start] using! (g.unique H s).symm

lemma mirrorY_action (h : ∀ x y, F x (-y) = F x y) (g : CompleteFlow (vector F w) Φ)
    (s : ℝ) (p : State) : Φ s (mirrorY p) = mirrorY (Φ s p) := by
  have hx (x y : ℝ) : gradX F x (-y) = gradX F x y := by simp only [gradX,h]
  have hy (x y : ℝ) : gradY F x (-y) = -gradY F x y := by
    have H := deriv_comp_neg (fun r => F x r) y
    simp only [h] at H
    exact (neg_eq_iff_eq_neg.mp H.symm)
  let γ := fun r => mirrorY (Φ r p)
  have H (r : ℝ) : HasDerivAt γ (vector F w (γ r)) r := by
    obtain ⟨x,y,a⟩ := coordinates (g.motion p r)
    convert! ((x.prodMk y.neg).prodMk a.neg) using 1
    simp only [γ,mirrorY,vector,turn,asMap,h,hx,hy,cos_neg,sin_neg,Prod.mk.injEq]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> first | trivial | ring
  simpa only [γ,g.start] using! (g.unique H s).symm

inductive ReflectRel : Bundle 1 → Bundle 1 → Prop
  | horizontal (p : State) : ReflectRel (proj 1 p) (proj 1 (mirrorX p))
  | vertical (p : State) : ReflectRel (proj 1 p) (proj 1 (mirrorY p))

abbrev IntervalSpace := Factor ReflectRel
def intervalMeasure := factorVolume ReflectRel (flat 1)

lemma reflection_respects (d : Data P t e) (g : CompleteFlow (vector (metricLog P t e) w) Φ) :
    Respects ReflectRel (descend 1 Φ) := by
  have D := deck_vector d w
  have a := action_descend D g 1
  refine ⟨a.start,a.action,fun s => (Dynamics.TorusAction.atTime a s).measurable,?_⟩
  intro s x y h
  cases h with
  | horizontal p =>
    rw [proj_flow D g,proj_flow D g,mirrorX_action (log_evenX d) g]
    exact .horizontal _
  | vertical p =>
    rw [proj_flow D g,proj_flow D g,mirrorY_action (log_evenY d) g]
    exact .vertical _

/-- In a representative state the momentum radius is exp(F)/k. -/
def momentum (F : ℝ → ℝ → ℝ) (k : ℝ) (p : State) :=
  Mechanics.polar (amplitude k (asMap F p.1)) p.2

theorem reflected_momenta (d : Data P t e) (k : ℝ) (p : State) :
    let m := momentum (metricLog P t e) k
    m (mirrorX p) = (-(m p).1,(m p).2) ∧ m (mirrorY p) = ((m p).1,-(m p).2) := by
  simp [momentum,mirrorX,mirrorY,asMap,log_evenX d,log_evenY d,Mechanics.polar]

end Gases.Surface
