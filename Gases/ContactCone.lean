module

public import Gases.Frame
public import Gases.Hamilton

@[expose] public section
/-! The derivative of the geodesic flow preserves the contact planes.
Transport in those planes is the scalar Jacobi equation. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Filter Topology
open scoped ContDiff

variable {F P : ℝ → ℝ → ℝ} {γ u : Trajectory} {t e z : ℝ} {Φ : ℝ → State → State}

lemma d_contact (h : Smooth₂ F) (a : HasDerivAt γ (vector F unitRate (γ z)) z)
    (b : HasDerivAt u (linearField F (γ z) (u z)) z) :
    HasDerivAt (fun s => contact F (γ s) (u s)) 0 z := by
  obtain ⟨x,y,_⟩ := coordinates b
  have θ := (coordinates a).2.2
  convert! (push_along h a).exp.fun_mul ((θ.cos.fun_mul x).fun_add (θ.sin.fun_mul y)) using 1
  simp only [vector,unitRate,linearField,speed,turn,push,X,Y]
  have := Real.exp_pos (asMap F (γ z).1)
  simp only [exp_neg]
  field_simp
  ring

lemma d_J (h : Smooth₂ F) (a : HasDerivAt γ (vector F unitRate (γ z)) z)
    (b : HasDerivAt u (linearField F (γ z) (u z)) z) :
    HasDerivAt (fun s => J F (γ s) (u s)) (R F (γ z) (u z)) z := by
  obtain ⟨x,y,_⟩ := coordinates b
  have θ := (coordinates a).2.2
  convert! (push_along h a).exp.fun_mul ((θ.cos.fun_mul y).fun_sub (θ.sin.fun_mul x)) using 1
  simp only [vector,unitRate,linearField,speed,turn,push,R,X,Y,exp_neg]
  have := Real.exp_pos (asMap F (γ z).1)
  field_simp
  linear_combination -(asMap (gradX F) (γ z).1 * (u z).1.2 -
    asMap (gradY F) (γ z).1 * (u z).1.1 + (u z).2) * cos_sq_add_sin_sq (γ z).2

lemma d_R (h : Smooth₂ F) (a : HasDerivAt γ (vector F unitRate (γ z)) z)
    (b : HasDerivAt u (linearField F (γ z) (u z)) z) :
    HasDerivAt (fun s => R F (γ s) (u s))
      (-(gaussian F (γ z).1.1 (γ z).1.2 * J F (γ z) (u z))) z := by
  obtain ⟨x,y,θ⟩ := coordinates b
  have dx := push_along (smooth_X h) a
  have dy := push_along (smooth_Y h) a
  convert! ((dx.fun_mul y).fun_sub (dy.fun_mul x)).fun_add θ using 1
  have lp : lap F (γ z).1.1 (γ z).1.2 =
      gradX (gradX F) (γ z).1.1 (γ z).1.2 + gradY (gradY F) (γ z).1.1 (γ z).1.2 := rfl
  rw [gaussian,lp,neg_mul 2,exp_neg,exp_sq]
  simp only [vector,unitRate,linearField,speed,turn,push,J,X,Y,scale,asMap,mixed h,exp_neg]
  have := Real.exp_pos (F (γ z).1.1 (γ z).1.2)
  field_simp
  ring

def liftT (Φ : ℝ → State → State) (p v : State) (s : ℝ) :=
  fderiv ℝ (Φ s) p v

lemma t_motion (h : Smooth₂ F) (g : TangentFlow (vector F unitRate) Φ)
    (p v : State) (s : ℝ) :
    HasDerivAt (liftT Φ p v) (linearField F (Φ s p) (liftT Φ p v s)) s := by
  rw [← linear_field h]
  exact g.eval p s

theorem contact_preserved (h : Smooth₂ F) (g : TangentFlow (vector F unitRate) Φ)
    (p v : State) (s : ℝ) : contact F (Φ s p) (liftT Φ p v s) = contact F p v := by
  let f (z : ℝ) := contact F (Φ z p) (liftT Φ p v z)
  have a (z : ℝ) : HasDerivAt f 0 z := d_contact h (g.motion p z) (t_motion h g p v z)
  have he := is_const_of_deriv_eq_zero (f := f) (fun z => (a z).differentiableAt)
    (fun z => (a z).deriv) s 0
  have eq : Φ 0 = id := funext g.start
  simpa only [f,liftT,eq,fderiv_id,ContinuousLinearMap.id_apply,id_eq] using! he

def quadratic (F : ℝ → ℝ → ℝ) (p v : State) := J F p v * R F p v

theorem flow_cone (d : Data P t e) (g : TangentFlow (vector (metricLog P t e) unitRate) Φ)
    (p v : State) (hv : v ≠ 0) (hc : contact (metricLog P t e) p v = 0)
    (hi : 0 ≤ quadratic (metricLog P t e) p v)
    (s : ℝ) (hs : 0 < s) (ha : gaussian (metricLog P t e) p.1.1 p.1.2 < 0)
    (hb : gaussian (metricLog P t e) (Φ s p).1.1 (Φ s p).1.2 < 0) :
    contact (metricLog P t e) (Φ s p) (fderiv ℝ (Φ s) p v) = 0 ∧
    0 < quadratic (metricLog P t e) (Φ s p) (fderiv ℝ (Φ s) p v) := by
  let F := metricLog P t e
  have h : Smooth₂ F := log_smooth d
  let γ := fun z => Φ z p
  let u := liftT Φ p v
  let q := ray F unitRate γ
  have geo (z : ℝ) : Geodesic F q z := is_geodesic h (g.motion p z)
  have g₀ : Φ 0 = id := funext g.start
  have q₀ : curvatureAlong F q 0 < 0 := by simpa [curvatureAlong,q,ray,γ,g₀] using! ha
  have eq (z : ℝ) : BG.Field (curvatureAlong F q)
      (fun r => J F (γ r) (u r)) (fun r => R F (γ r) (u r)) z :=
    ⟨d_J h (g.motion p z) (t_motion h g p v z),d_R h (g.motion p z) (t_motion h g p v z)⟩
  have a : u 0 = v := by simp [u,liftT,g₀]
  have b : γ 0 = p := g.start p
  refine ⟨(contact_preserved h g p v s).trans hc,geodesic_cone d geo hs q₀ hb
    (fun z _ => eq z) ?_ ?_⟩
  · rw [a,b]
    exact nonzero_frame F p hv hc
  · rw [a,b]
    exact hi

end Gases.Surface
