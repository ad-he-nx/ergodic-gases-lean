module

public import Gases.Models

public import Gases.QuotientFlows

@[expose] public section
/-! Reconstruction of the two particles in the square, in local Euclidean
coordinates. The center has velocity Q/2 and the relative momentum is
one half of the difference of the particle momenta. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Dynamics
open Cap (Path)
open Mechanics (norm2)

def particle (a Q : Point) (q : Path) (sign : ℝ) : Path where
  x s := a.1 + s*(Q.1/2) + sign*q.x s/2
  y s := a.2 + s*(Q.2/2) + sign*q.y s/2
  u s := Q.1/2 + sign*q.u s
  v s := Q.2/2 + sign*q.v s

variable {P F : ℝ → ℝ → ℝ} {e t s : ℝ} {S : ℝ → State → State}

lemma particle_motion {q : Path} (a Q : Point) (sign : ℝ)
    (h : Hamilton (fun z w => -F z w) 1 q s) :
    let p := particle a Q q sign
    HasDerivAt p.x (p.u s) s ∧ HasDerivAt p.y (p.v s) s ∧
    HasDerivAt p.u (sign * -gradX F (q.x s) (q.y s)) s ∧
    HasDerivAt p.v (sign * -gradY F (q.x s) (q.y s)) s := by
  have dn (f : ℝ → ℝ) (x : ℝ) : deriv (fun z => -f z) x = -deriv f x := deriv.neg
  refine ⟨?_,?_,?_,?_⟩
  · convert! (((hasDerivAt_id' s).mul_const (Q.1/2)).const_add a.1).fun_add
      ((h.dx.const_mul sign).div_const 2) using 1
    simp only [particle]
    ring
  · convert! (((hasDerivAt_id' s).mul_const (Q.2/2)).const_add a.2).fun_add
      ((h.dy.const_mul sign).div_const 2) using 1
    simp only [particle]
    ring
  · have H := (h.du.const_mul sign).const_add (Q.1/2)
    simpa only [particle,gradX,dn] using! H
  · have H := (h.dv.const_mul sign).const_add (Q.2/2)
    simpa only [particle,gradY,dn] using! H

theorem pair_motion {q : Path} (a Q : Point) (h : Hamilton (fun z w => -F z w) 1 q s) :
    PairMotion F Q (particle a Q q 1) (particle a Q q (-1)) s := by
  obtain ⟨x,y,u,v⟩ := particle_motion a Q 1 h
  obtain ⟨X,Y,U,V⟩ := particle_motion a Q (-1) h
  have ex : (particle a Q q 1).x s - (particle a Q q (-1)).x s = q.x s := by
    simp only [particle]; ring
  have ey : (particle a Q q 1).y s - (particle a Q q (-1)).y s = q.y s := by
    simp only [particle]; ring
  refine ⟨x,y,X,Y,?_,?_,?_,?_,?_,?_⟩
  · rw [ex,ey]; simpa only [one_mul] using! u
  · rw [ex,ey]; simpa only [one_mul] using! v
  · rw [ex,ey]; simpa only [neg_one_mul,neg_neg] using! U
  · rw [ex,ey]; simpa only [neg_one_mul,neg_neg] using! V
  · ext <;> simp only [particle] <;> ring
  · rw [ex,ey]
    have en := h.energy
    simp only [particle,Cap.Path.w,norm2] at en ⊢
    linarith

theorem square_particles (d : Data P t e) (g : Mech (metricLog P t e) pairK S)
    (p : State) (a Q : Point) (z : ℝ) :
    let q := relativeSquare (metricLog P t e) S p
    PairMotion (U P t e) Q (particle a Q q 1) (particle a Q q (-1)) z :=
  pair_motion a Q (square_hamilton d g p z)

/-- The shifted representatives produce identical two-particle positions
and identical mechanical momenta. -/
theorem square_identification (d : Data P t e) (p : State) (a : Center) (i : Fin 2) :
    let p' := p + (shift i,(0:ℝ))
    positions p' (a+halfTurn i) = positions p a ∧
    momentum (metricLog P t e) pairK p' = momentum (metricLog P t e) pairK p := by
  refine ⟨shift_positions p a i,?_⟩
  simp only [momentum,Prod.fst_add,Prod.snd_add,add_zero,shift_period d i _]

end Gases.Surface
