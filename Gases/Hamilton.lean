module

public import Gases.Models

public import Gases.Trajectories

@[expose] public section
/-! Hamilton's equations on the universal cover. The kinetic energy is
c times the sum of the momentum squares, and B is the negative of the
potential. The angular speed is expressed using k = √c. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE
open Cap (Path)
open scoped ContDiff

def amplitude (k r : ℝ) := exp r/k
def mechanical (k : ℝ) (F : ℝ → ℝ → ℝ) (γ : Trajectory) := ray F (amplitude k) γ

variable {F P : ℝ → ℝ → ℝ} {k e t s : ℝ} {γ : Trajectory}

lemma partial_x (h : Smooth₂ F) (x y : ℝ) :
    HasDerivAt (fun z => F z y) (gradX F x y) x := by
  have H := (show Differentiable ℝ (asMap F) from h.differentiable (by simp)) (x,y)
  exact (H.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))).differentiableAt.hasDerivAt

lemma partial_y (h : Smooth₂ F) (x y : ℝ) :
    HasDerivAt (fun z => F x z) (gradY F x y) y := by
  have H := (show Differentiable ℝ (asMap F) from h.differentiable (by simp)) (x,y)
  exact (H.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' _))).differentiableAt.hasDerivAt

lemma exp_sq (z : ℝ) : exp (2*z) = exp z ^ 2 := by rw [two_mul,exp_add,pow_two]

set_option maxHeartbeats 600000 in
theorem hamiltonian_lift (d : Data P t e) (hk : k ≠ 0)
    (h : HasDerivAt γ (vector (metricLog P t e) (physicalRate k) (γ s)) s) :
    Hamilton (A P t e) (k^2) (mechanical k (metricLog P t e) γ) s := by
  let F := metricLog P t e
  have hf : Smooth₂ F := log_smooth d
  let x := (γ s).1.1
  let y := (γ s).1.2
  obtain ⟨hx,hy,hθ⟩ := components h
  have dh := (chain_xy (q := ray F (physicalRate k) γ) hf hx hy).exp.div_const k
  constructor
  · convert! hx using 1
    simp only [mechanical,ray,physicalRate,amplitude]
    field_simp
  · convert! hy using 1
    simp only [mechanical,ray,physicalRate,amplitude]
    field_simp
  · have eq : gradX (A P t e) x y = exp (2*F x y)*(2*gradX F x y) :=
      ((partial_x hf x y).const_mul 2).exp.deriv
    convert! dh.fun_mul hθ.cos using 1
    change gradX (A P t e) x y = _
    rw [eq,exp_sq]
    simp only [F,x,y,along,turn,asMap,ray,physicalRate]
    field_simp
    linear_combination -(gradX (metricLog P t e) (γ s).1.1 (γ s).1.2) * cos_sq_add_sin_sq (γ s).2
  · have eq : gradY (A P t e) x y = exp (2*F x y)*(2*gradY F x y) :=
      ((partial_y hf x y).const_mul 2).exp.deriv
    convert! dh.fun_mul hθ.sin using 1
    change gradY (A P t e) x y = _
    rw [eq,exp_sq]
    simp only [F,x,y,along,turn,asMap,ray,physicalRate]
    field_simp
    linear_combination -(gradY (metricLog P t e) (γ s).1.1 (γ s).1.2) * cos_sq_add_sin_sq (γ s).2
  · rw [mechanical,ray_speed,A,exp_sq]
    simp only [ray,asMap,amplitude]
    field_simp
    ring

def relative (q : Path) : Path where
  x s := (q.x s + q.y s)/2
  y s := (q.x s - q.y s)/2
  u s := q.u s + q.v s
  v s := q.u s - q.v s

lemma undo_relative (q : Path) (s : ℝ) :
    (relative q).x s + (relative q).y s = q.x s ∧
    (relative q).x s - (relative q).y s = q.y s := by
  unfold relative
  constructor <;> dsimp <;> ring

theorem relative_hamiltonian (d : Data P t e) {q : Path} (h : Hamilton (A P t e) 2 q s) :
    Hamilton (fun z w => -U P t e z w) 1 (relative q) s := by
  let z := (relative q).x s
  let w := (relative q).y s
  obtain ⟨ex,ey⟩ := undo_relative q s
  have hd := (show Differentiable ℝ (asMap (A P t e)) from
    (metric_properties d).smooth.differentiable (by simp)) (z+w,z-w)
  have he : (fun a b => -U P t e a b) = fun a b => A P t e (a+b) (a-b) := by
    funext a b; simp [U]
  rw [he]
  constructor
  · convert! (h.dx.fun_add h.dy).div_const 2 using 1
    simp only [relative]
    ring
  · convert! (h.dx.fun_sub h.dy).div_const 2 using 1
    simp only [relative]
    ring
  · have dg := hd.hasFDerivAt.comp_hasDerivAt z
      (((hasDerivAt_id' z).add_const w).prodMk ((hasDerivAt_id' z).sub_const w))
    have eq : gradX (fun a b => A P t e (a+b) (a-b)) z w =
        fderiv ℝ (asMap (A P t e)) (z+w,z-w) (e₁+e₂) := by
      rw [show e₁+e₂ = (1,1) by simp [e₁,e₂]]
      exact dg.deriv
    rw [eq,map_add,← congrFun (differential_X (metric_properties d).smooth) (z+w,z-w),
        ← congrFun (differential_Y (metric_properties d).smooth) (z+w,z-w)]
    unfold z w
    rw [ex,ey]
    exact h.du.fun_add h.dv
  · have dg := hd.hasFDerivAt.comp_hasDerivAt w
      (((hasDerivAt_id' w).const_add z).prodMk ((hasDerivAt_id' w).const_sub z))
    have eq : gradY (fun a b => A P t e (a+b) (a-b)) z w =
        fderiv ℝ (asMap (A P t e)) (z+w,z-w) (e₁-e₂) := by
      rw [show e₁-e₂ = (1,-1) by simp [e₁,e₂]]
      exact dg.deriv
    rw [eq,map_sub,← congrFun (differential_X (metric_properties d).smooth) (z+w,z-w),
        ← congrFun (differential_Y (metric_properties d).smooth) (z+w,z-w)]
    unfold z w
    rw [ex,ey]
    exact h.du.fun_sub h.dv
  · rw [ex,ey]
    have en := h.energy
    simp only [relative,Cap.Path.w] at en ⊢
    linarith

end Gases.Surface
