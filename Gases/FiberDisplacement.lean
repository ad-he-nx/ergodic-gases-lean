module

public import Gases.Models

public import Gases.FiberMaps

@[expose] public section
/-! Displacement, defined in physical coordinates on the square.
The center torus uses unit coordinates, so displacements are multiplied by π. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Dynamics Relation

local instance unitCircFiber : Fact (0 < (1:ℝ)) := ⟨by positivity⟩

lemma displacement_meas : Measurable (fun z : Center × Center => displacement z.1 z.2) := by
  have m (i : Fin 2) : Measurable (fun z : Center × Center => z.1 i-z.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i).comp measurable_snd)
  have h (i : Fin 2) : Measurable (fun z : Center × Center =>
      takeCoord (L:=1) (z.1 i-z.2 i) * π) := (takeCoord_meas.comp (m i)).mul_const π
  exact (h 0).prodMk (h 1)

lemma U_desc_meas {U₀ : ℝ → ℝ → ℝ} (h : Smooth₂ U₀) : Measurable (U_desc U₀) :=
  h.continuous.measurable.comp displacement_meas

def relPos (p : State) : Point := ((p.1.1 + p.1.2)/2,(p.1.1 - p.1.2)/2)

lemma projectRel_displacement (a b : Center) : projectRel (displacement a b) = a-b := by
  ext i
  fin_cases i <;> simp [projectRel,displacement,mul_div_cancel_right₀ _ pi_ne_zero,takeCoord_proj]

lemma positions_sub (p : State) (a : Center) :
    (positions p a).1 - (positions p a).2 = projectRel (relPos p) := by
  have h : (positions p a).1 - (positions p a).2 = offsetPair p + offsetPair p := by
    simp only [positions]
    abel
  rw [h]
  ext i
  simp only [offsetPair,projectRel,relPos,Pi.add_apply]
  have hp := Real.pi_ne_zero
  split <;> rw [← AddCircle.coe_add] <;> congr 1 <;> field_simp <;> ring

lemma projectRel_eq {z w : Point} (h : projectRel z = projectRel w) :
    ∃ n m : ℤ, z.1 = w.1 + n • π ∧ z.2 = w.2 + m • π := by
  have step {a b : ℝ} (h : ((a/π : ℝ) : UnitAddCircle) = ((b/π : ℝ) : UnitAddCircle)) :
      ∃ n : ℤ, a = b + n • π := by
    have e : (((a-b)/π : ℝ) : UnitAddCircle) = 0 := by
      rw [sub_div,AddCircle.coe_sub,h,sub_self]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp e
    rw [zsmul_eq_mul,mul_one] at hn
    have a₀ := (div_eq_iff pi_ne_zero).mp hn.symm
    exact ⟨n,by rw [zsmul_eq_mul]; linarith⟩
  have x := congrFun h 0
  have y := congrFun h 1
  simp [projectRel] at x y
  obtain ⟨n,hn⟩ := step x
  obtain ⟨m,hm⟩ := step y
  exact ⟨n,m,hn,hm⟩

lemma U_desc_positions {P : ℝ → ℝ → ℝ} {e t : ℝ} (d : Data P t e) (p : State) (a : Center) :
    U_desc (U P t e) (positions p a) = - A P t e p.1.1 p.1.2 := by
  have h := (projectRel_displacement (positions p a).1 (positions p a).2).trans (positions_sub p a)
  obtain ⟨n,m,hx,hy⟩ := projectRel_eq h
  have x (w : ℝ) : Function.Periodic (fun z => U P t e z w) π := fun z => U_period d z w
  have y (z : ℝ) : Function.Periodic (U P t e z) π := U_period₂ d z
  rw [U_desc,hx,hy,(y _).zsmul m _]
  have h₁ := (x (relPos p).2).zsmul n (relPos p).1
  refine h₁.trans ?_
  rw [U,show (relPos p).1 + (relPos p).2 = p.1.1 by simp only [relPos]; ring,
    show (relPos p).1 - (relPos p).2 = p.1.2 by simp only [relPos]; ring]

lemma positions_eq_of_rel (b : Center × Center) (p : State)
    (h : relPos p = displacement b.1 b.2) : positions p (b.1-offsetPair p) = b := by
  have he := positions_sub p (b.1-offsetPair p)
  rw [h,projectRel_displacement] at he
  have eq : (positions p (b.1-offsetPair p)).1 = b.1 := sub_add_cancel _ _
  rw [eq] at he
  exact Prod.ext eq (sub_right_inj.mp he)

lemma relPos_rotate (w : Point) (θ : ℝ) : relPos (Mechanics.rotate w,θ) = w := by
  ext <;> simp only [relPos,Mechanics.rotate] <;> ring

lemma positions_onto (b : Center × Center) : ∃ p a, positions p a = b := by
  let p : State := (Mechanics.rotate (displacement b.1 b.2),0)
  exact ⟨p,_,positions_eq_of_rel b p (relPos_rotate _ _)⟩

end Gases.Surface
