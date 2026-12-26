module

public import Gases.ContactCone
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
/-! Liouville identity for the geodesic flow. In the moving frame the
first coordinate is constant and the other two preserve oriented area. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Filter Topology
open scoped ContDiff

def area (F : ℝ → ℝ → ℝ) (p u v : State) :=
  J F p u * R F p v - J F p v * R F p u

def vol3 (F : ℝ → ℝ → ℝ) (p u v w : State) :=
  contact F p u * area F p v w - contact F p v * area F p u w +
  contact F p w * area F p u v

def triple (u v w : State) :=
  u.1.1*(v.1.2*w.2 - v.2*w.1.2) - u.1.2*(v.1.1*w.2 - v.2*w.1.1) +
  u.2*(v.1.1*w.1.2 - v.1.2*w.1.1)

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}

lemma area_preserved (h : Smooth₂ F) (g : TangentFlow (vector F unitRate) Φ)
    (p u v : State) (s : ℝ) :
    area F (Φ s p) (liftT Φ p u s) (liftT Φ p v s) = area F p u v := by
  let f (z : ℝ) := area F (Φ z p) (liftT Φ p u z) (liftT Φ p v z)
  have a (z : ℝ) : HasDerivAt f 0 z := by
    have j (w) := d_J h (g.motion p z) (t_motion h g p w z)
    have r (w) := d_R h (g.motion p z) (t_motion h g p w z)
    convert! ((j u).fun_mul (r v)).fun_sub ((j v).fun_mul (r u)) using 1
    ring
  have he := is_const_of_deriv_eq_zero (f := f) (fun z => (a z).differentiableAt)
    (fun z => (a z).deriv) s 0
  have eq : Φ 0 = id := funext g.start
  simpa only [f,liftT,eq,fderiv_id,ContinuousLinearMap.id_apply,id_eq] using! he

lemma vol_preserved (h : Smooth₂ F) (g : TangentFlow (vector F unitRate) Φ)
    (p u v w : State) (s : ℝ) :
    vol3 F (Φ s p) (liftT Φ p u s) (liftT Φ p v s) (liftT Φ p w s) = vol3 F p u v w := by
  simp only [vol3,area_preserved h g,contact_preserved h g]

set_option maxHeartbeats 600000 in
lemma vol_identity (F : ℝ → ℝ → ℝ) (p u v w : State) :
    vol3 F p u v w = exp (2*asMap F p.1) * triple u v w := by
  rw [exp_sq]
  simp only [vol3,area,contact,J,R,scale]
  have e := cos_sq_add_sin_sq p.2
  unfold triple
  linear_combination exp (asMap F p.1)^2 * (u.1.1*(v.1.2*w.2 - v.2*w.1.2) -
    u.1.2*(v.1.1*w.2 - v.2*w.1.1) + u.2*(v.1.1*w.1.2 - v.1.2*w.1.1)) * e

def xyz : State ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1.1,p.1.2,p.2]
  invFun v := ((v 0,v 1),v 2)
  left_inv _ := rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

def basis3 (i : Fin 3) : State := xyz.symm (Pi.single i 1)

lemma det3 (M : State →L[ℝ] State) :
    M.det = triple (M (basis3 0)) (M (basis3 1)) (M (basis3 2)) := by
  change LinearMap.det M.toLinearMap = _
  rw [← LinearMap.det_conj _ xyz,← LinearMap.det_toMatrix',Matrix.det_fin_three]
  simp only [LinearMap.toMatrix'_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe,basis3,show ∀ x, xyz x 0 = x.1.1 from fun _ => rfl,
    show ∀ x, xyz x 1 = x.1.2 from fun _ => rfl,show ∀ x, xyz x 2 = x.2 from fun _ => rfl]
  unfold triple
  ring

lemma triple_basis : triple (basis3 0) (basis3 1) (basis3 2) = 1 := by
  refine (det3 (ContinuousLinearMap.id ℝ State)).symm.trans ?_
  change LinearMap.det (LinearMap.id : State →ₗ[ℝ] State) = 1
  simp

theorem liouville (h : Smooth₂ F) (g : TangentFlow (vector F unitRate) Φ)
    (p : State) (s : ℝ) :
    exp (2*asMap F (Φ s p).1) * |(fderiv ℝ (Φ s) p).det| = exp (2*asMap F p.1) := by
  have H := vol_preserved h g p (basis3 0) (basis3 1) (basis3 2) s
  rw [vol_identity,vol_identity,triple_basis,mul_one] at H
  rw [det3,← abs_of_pos (exp_pos (2*asMap F (Φ s p).1)),← abs_mul]
  exact (congrArg abs H).trans (abs_of_pos (exp_pos _))

end Gases.Surface
