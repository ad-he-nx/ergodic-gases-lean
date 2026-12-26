module

public import Gases.Tangent
public import Gases.Trajectories

@[expose] public section
/-! The contact component and the two transverse coordinates of a tangent
vector to the lifted unit tangent bundle, in a moving orthonormal frame. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Filter Topology
open scoped ContDiff

abbrev X (F : ℝ → ℝ → ℝ) (p : State) := asMap (gradX F) p.1
abbrev Y (F : ℝ → ℝ → ℝ) (p : State) := asMap (gradY F) p.1
abbrev scale (F : ℝ → ℝ → ℝ) (p : State) := exp (asMap F p.1)
abbrev speed (F : ℝ → ℝ → ℝ) (p : State) := exp (-asMap F p.1)
def push (F : ℝ → ℝ → ℝ) (p u : State) := X F p * u.1.1 + Y F p * u.1.2

def contact (F : ℝ → ℝ → ℝ) (p u : State) :=
  scale F p * (cos p.2 * u.1.1 + sin p.2 * u.1.2)
def J (F : ℝ → ℝ → ℝ) (p u : State) :=
  scale F p * (cos p.2 * u.1.2 - sin p.2 * u.1.1)
def R (F : ℝ → ℝ → ℝ) (p u : State) :=
  X F p * u.1.2 - Y F p * u.1.1 + u.2

def linearField (F : ℝ → ℝ → ℝ) (p u : State) : State :=
  let v := speed F p
  let c := cos p.2
  let s := sin p.2
  let r := push F p u
  ((-v*(r*c+s*u.2),v*(c*u.2-r*s)),
    v*(push (gradY F) p u*c - push (gradX F) p u*s -
      (Y F p*s+X F p*c)*u.2 - r*turn F p))

variable {F : ℝ → ℝ → ℝ} {γ : Trajectory} {u : State} {t : ℝ}

lemma coordinates (d : HasDerivAt γ u t) :
    HasDerivAt (fun z => (γ z).1.1) u.1.1 t ∧
    HasDerivAt (fun z => (γ z).1.2) u.1.2 t ∧
    HasDerivAt (fun z => (γ z).2) u.2 t := by
  have hp := (ContinuousLinearMap.fst ℝ Point ℝ).hasFDerivAt.comp_hasDerivAt _ d
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hp,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hp,
    (ContinuousLinearMap.snd ℝ Point ℝ).hasFDerivAt.comp_hasDerivAt _ d⟩

lemma push_along (h : Smooth₂ F) (d : HasDerivAt γ u t) :
    HasDerivAt (fun z => asMap F (γ z).1) (push F (γ t) u) t := by
  let q : Cap.Path := ⟨fun z => (γ z).1.1,fun z => (γ z).1.2,fun _ => u.1.1,fun _ => u.1.2⟩
  exact chain_xy (q := q) h (coordinates d).1 (coordinates d).2.1

lemma linear_field_deriv (h : Smooth₂ F) (d : HasDerivAt γ u t) :
    HasDerivAt (fun z => vector F unitRate (γ z)) (linearField F (γ t) u) t := by
  have f := (push_along h d).neg.exp
  have c := (coordinates d).2.2.cos
  have s := (coordinates d).2.2.sin
  have a := (push_along (smooth_X h) d).fun_mul s
  have b := (push_along (smooth_Y h) d).fun_mul c
  convert! ((f.fun_mul c).prodMk (f.fun_mul s)).prodMk (f.fun_mul (b.sub a)) using 1
  simp only [linearField,Prod.mk.injEq,speed,X,Y,turn,Pi.neg_apply,Pi.sub_apply]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> ring

lemma linear_field (h : Smooth₂ F) (p u : State) :
    fderiv ℝ (vector F unitRate) p u = linearField F p u := by
  let g (t : ℝ) := p + t • u
  have dg : HasDerivAt g u 0 := by
    simpa [g] using! (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p)
  have he := (vector_smooth h unit_smooth).differentiable (by simp) (g 0)
  have H := (he.hasFDerivAt.comp_hasDerivAt _ dg).unique (linear_field_deriv h dg)
  simpa only [g,zero_smul,add_zero] using! H

lemma transverse (F : ℝ → ℝ → ℝ) (p : State) : contact F p (vector F unitRate p) = 1 := by
  simp only [contact,vector,unitRate,scale,Real.exp_neg]
  have := Real.exp_pos (asMap F p.1)
  field_simp
  exact cos_sq_add_sin_sq _

lemma nonzero_frame (F : ℝ → ℝ → ℝ) (p : State) {u : State}
    (hu : u ≠ 0) (hc : contact F p u = 0) : J F p u ≠ 0 ∨ R F p u ≠ 0 := by
  by_contra! h
  have m := (exp_pos (asMap F p.1)).ne'
  have a := (mul_eq_zero.mp hc).resolve_left m
  have b := (mul_eq_zero.mp h.1).resolve_left m
  have H := cos_sq_add_sin_sq p.2
  have x : u.1.1 = 0 := by
    linear_combination cos p.2*a - sin p.2*b - u.1.1*H
  have y : u.1.2 = 0 := by
    linear_combination sin p.2*a + cos p.2*b - u.1.2*H
  have z : u.2 = 0 := by simpa [R,x,y] using! h.2
  exact hu (by ext <;> assumption)

end Gases.Surface
