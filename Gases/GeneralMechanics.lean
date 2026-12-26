module

public import Gases.Models

public import Gases.GeneralVolume
public import Gases.FiberParticles
public import Gases.FiberTrajectories

@[expose] public section
/-! Hamilton's equations and measure-preserving quotients for either
smooth or analytic conformal data. -/
noncomputable section
namespace Gases.General
open Set Real Surface Pole ODE Topology MeasureTheory Filter Dynamics
open scoped NNReal ContDiff ENNReal

variable {F : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {k : ℝ} {N : ℕ}
    {Φ Ψ I S : ℝ → State → State}

open Cap (Path)
variable {s : ℝ} {γ : Trajectory}

theorem A_smooth (d : Symmetric F) : ContDiff ℝ ∞ (fun p : Point => A F p.1 p.2) :=
  (contDiff_const.mul d.smooth).exp

theorem A_pos (F : ℝ → ℝ → ℝ) (x y : ℝ) : 0 < A F x y := exp_pos _

theorem V_smooth (d : Symmetric F) : ContDiff ℝ ∞ (fun p : Point => V F p.1 p.2) :=
  (((A_smooth d).neg.sub (wall_smooth.comp contDiff_fst)).sub (wall_smooth.comp contDiff_snd))

theorem total_potential (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    W x + W y + V F x y = -A F x y := by unfold V; ring

theorem U_smooth (d : Symmetric F) : ContDiff ℝ ∞ (fun p : Point => U F p.1 p.2) := by
  have H : ContDiff ℝ ∞ (fun p : Point => (p.1+p.2,p.1-p.2)) := by fun_prop
  exact ((A_smooth d).comp H).neg

lemma shift_period (d : Symmetric F) (i : Fin 2) :
    Function.Periodic (asMap F) (shift i) := by
  have a := d.diag
  unfold shift
  split
  · exact a
  · rw [show dyπ = dxπ + -py by ext <;> simp [dyπ,dxπ,py]; ring]
    exact a.add_period (d.y).neg

theorem U_period (d : Symmetric F) (z w : ℝ) : U F (z+π) w = U F z w := by
  rw [U,U,show z+π+w = z+w+π by ring,show z+π-w = z-w+π by ring]
  have h : F (z+w+π) (z-w+π) = F (z+w) (z-w) := d.diag (z+w,z-w)
  rw [A,A,h]

theorem U_period₂ (d : Symmetric F) (z w : ℝ) : U F z (w+π) = U F z w := by
  rw [U,U,show z+(w+π) = z+w+π by ring,show z-(w+π) = z-w+(-π) by ring]
  have h : F (z+w+π) (z-w+(-π)) = F (z+w) (z-w) := shift_period d 1 (z+w,z-w)
  rw [A,A,h]

theorem hamiltonian_lift (d : Symmetric F) (hk : k ≠ 0)
    (h : HasDerivAt γ (vector F (physicalRate k) (γ s)) s) :
    Hamilton (A F) (k^2) (mechanical k F γ) s := by
  have hf : Smooth₂ F := d.smooth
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
  · have eq : gradX (A F) x y = exp (2*F x y)*(2*gradX F x y) :=
      ((partial_x hf x y).const_mul 2).exp.deriv
    convert! dh.fun_mul hθ.cos using 1
    change gradX (A F) x y = _
    rw [eq,exp_sq]
    simp only [x,y,along,turn,asMap,ray,physicalRate]
    field_simp
    linear_combination -(gradX F (γ s).1.1 (γ s).1.2) * cos_sq_add_sin_sq (γ s).2
  · have eq : gradY (A F) x y = exp (2*F x y)*(2*gradY F x y) :=
      ((partial_y hf x y).const_mul 2).exp.deriv
    convert! dh.fun_mul hθ.sin using 1
    change gradY (A F) x y = _
    rw [eq,exp_sq]
    simp only [x,y,along,turn,asMap,ray,physicalRate]
    field_simp
    linear_combination -(gradY F (γ s).1.1 (γ s).1.2) * cos_sq_add_sin_sq (γ s).2
  · rw [mechanical,ray_speed,A,exp_sq]
    simp only [ray,asMap,amplitude]
    field_simp
    ring

theorem relative_hamiltonian (d : Symmetric F) {q : Path} (h : Hamilton (A F) 2 q s) :
    Hamilton (fun z w => -U F z w) 1 (relative q) s := by
  let z := (relative q).x s
  let w := (relative q).y s
  obtain ⟨ex,ey⟩ := undo_relative q s
  have hd := (show Differentiable ℝ (asMap (A F)) from
    (A_smooth d).differentiable (by simp)) (z+w,z-w)
  have he : (fun a b => -U F a b) = fun a b => A F (a+b) (a-b) := by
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
    have eq : gradX (fun a b => A F (a+b) (a-b)) z w =
        fderiv ℝ (asMap (A F)) (z+w,z-w) (e₁+e₂) := by
      rw [show e₁+e₂ = (1,1) by simp [e₁,e₂]]
      exact dg.deriv
    rw [eq,map_add,← congrFun (differential_X (A_smooth d)) (z+w,z-w),
        ← congrFun (differential_Y (A_smooth d)) (z+w,z-w)]
    unfold z w
    rw [ex,ey]
    exact h.du.fun_add h.dv
  · have dg := hd.hasFDerivAt.comp_hasDerivAt w
      (((hasDerivAt_id' w).const_add z).prodMk ((hasDerivAt_id' w).const_sub z))
    have eq : gradY (fun a b => A F (a+b) (a-b)) z w =
        fderiv ℝ (asMap (A F)) (z+w,z-w) (e₁-e₂) := by
      rw [show e₁-e₂ = (1,-1) by simp [e₁,e₂]]
      exact dg.deriv
    rw [eq,map_sub,← congrFun (differential_X (A_smooth d)) (z+w,z-w),
        ← congrFun (differential_Y (A_smooth d)) (z+w,z-w)]
    unfold z w
    rw [ex,ey]
    exact h.du.fun_sub h.dv
  · rw [ex,ey]
    have en := h.energy
    simp only [relative,Cap.Path.w] at en ⊢
    linarith

lemma translation_respects (d : Symmetric F) (g : CompleteFlow (vector F w) Φ)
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
      have per := vector_period d.smooth w (shift_period d i)
      simp only [productAction,proj_flow D g,g.period per,← add_assoc]
      exact .step _ _ _

lemma reflection_respects (d : Symmetric F) (g : CompleteFlow (vector F w) Φ) :
    Respects ReflectRel (descend 1 Φ) := by
  have D := deck_vector d w
  have a := action_descend D g 1
  refine ⟨a.start,a.action,fun s => (Dynamics.TorusAction.atTime a s).measurable,?_⟩
  intro s x y h
  cases h with
  | horizontal p =>
    rw [proj_flow D g,proj_flow D g,mirrorX_action (d.evenX) g]
    exact .horizontal _
  | vertical p =>
    rw [proj_flow D g,proj_flow D g,mirrorY_action (d.evenY) g]
    exact .vertical _

theorem reflected_momenta (d : Symmetric F) (k : ℝ) (p : State) :
    let m := momentum F k
    m (mirrorX p) = (-(m p).1,(m p).2) ∧ m (mirrorY p) = ((m p).1,-(m p).2) := by
  simp [momentum,mirrorX,mirrorY,asMap,d.evenX,d.evenY,Mechanics.polar]

theorem unfolded_hamilton (d : Symmetric F) (g : Mech F wallK I)
    (p : State) (s : ℝ) :
    Hamilton (fun x y => -(W x + W y + V F x y)) (1/2)
      (unfoldInterval F I p) s := by
  have H := hamiltonian_lift d wall_pos.ne' (g.motion p s)
  have he : (fun x y => -(W x + W y + V F x y)) = A F := by
    funext x y
    rw [total_potential,neg_neg]
  rw [he]
  simpa only [wallK,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)] using! H

theorem square_hamilton (d : Symmetric F) (g : Mech F pairK S)
    (p : State) (s : ℝ) :
    Hamilton (fun z w => -U F z w) 1 (relativeSquare F S p) s := by
  apply relative_hamiltonian d
  simpa only [pairK,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using!
    hamiltonian_lift d pair_pos.ne' (g.motion p s)

/-- The conclusions reached for the actual quotient dynamics, with the
two remaining geodesic ergodicity implications displayed explicitly. -/
structure ModelConclusions (F : ℝ → ℝ → ℝ)
    (Φ I S : ℝ → State → State) : Prop where
  geodesic : TangentFlow (vector F unitRate) Φ
  interval : Mech F wallK I
  square : Mech F pairK S
  wall_equations : ∀ p s, Hamilton (fun x y => -(W x + W y + V F x y)) (1/2)
      (unfoldInterval F I p) s
  pair_equations : ∀ p s, Hamilton (fun z w => -U F z w) 1
      (relativeSquare F S p) s
  interval_result : ∃ h : Respects ReflectRel (descend 1 I),
    IsProbabilityMeasure intervalMeasure ∧ Preserves intervalMeasure h.flow ∧
    (SetErgodic (geoVolume F wallK 1) (descend 1 Φ) →
      SetErgodic intervalMeasure h.flow)
  square_result : ∃ h : ∀ Q : Momentum, Respects TranslateRel (productAction (descend 2 S) Q),
    IsProbabilityMeasure squareMeasure ∧ (∀ Q, Preserves squareMeasure (h Q).flow) ∧
    (SetErgodic (geoVolume F pairK 2) (descend 2 Φ) →
      ∃ L : Set Line, L.Countable ∧ ∀ Q ∉ ⋃ l ∈ L, l.carrier,
        SetErgodic squareMeasure (h Q).flow)

theorem models (d : Symmetric F) (geom : TangentFlow (vector F unitRate) Φ) :
    ∃ I S, ModelConclusions F Φ I S := by
  have g := geom.toCompleteFlow
  obtain ⟨I,i⟩ := lifted_flow d (physical_smooth wallK)
  obtain ⟨S,j⟩ := lifted_flow d (physical_smooth pairK)
  have r := reflection_respects d i
  have u := translation_respects d j
  have mi : Preserves (flat 1) (descend 1 I) := physical_preserves d wall_pos geom i
  have ms : Preserves (flat 2) (descend 2 S) := physical_preserves d pair_pos geom j
  refine ⟨I,S,geom,i,j,unfolded_hamilton d i,square_hamilton d j,
    ⟨r,interval_probability,r.invariant mi,fun he =>
      r.ergodic (mechanical_ergodic d wall_pos g i he)⟩,
    ⟨u,square_probability,fun Q => (u Q).invariant (product_preserves ms Q),?_⟩⟩
  intro he
  have rel := mechanical_ergodic d pair_pos g j he
  haveI : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  haveI : Fact (0 < 2*π) := ⟨by positivity⟩
  haveI : MeasureTheory.IsSeparable (flat 2) := isSeparable_of_sigmaFinite (flat 2)
  haveI : SecondCountableTopology (Lp ℂ 2 (flat 2)) := Lp.SecondCountableTopology
  obtain ⟨hc,good⟩ := product_outside_lines ms rel.functions
  refine ⟨_,hc,?_⟩
  intro Q hQ
  obtain ⟨a,b⟩ := good Q hQ
  exact (u Q).ergodic (ergodic_of_invariants a b)

theorem square_particles (d : Symmetric F) (g : Mech F pairK S)
    (p : State) (a Q : Point) (z : ℝ) :
    let q := relativeSquare F S p
    PairMotion (U F) Q (particle a Q q 1) (particle a Q q (-1)) z :=
  pair_motion a Q (square_hamilton d g p z)

/-- The shifted representatives produce identical two-particle positions
and identical mechanical momenta. -/
theorem square_identification (d : Symmetric F) (p : State) (a : Center) (i : Fin 2) :
    let p' := p + (shift i,(0:ℝ))
    positions p' (a+halfTurn i) = positions p a ∧
    momentum F pairK p' = momentum F pairK p := by
  refine ⟨shift_positions p a i,?_⟩
  simp only [momentum,Prod.fst_add,Prod.snd_add,add_zero,shift_period d i _]

theorem ergodic_both (d : Symmetric F) (m : ModelConclusions F Φ I S)
    (E : SetErgodic (geoVolume F pairK 2) (descend 2 Φ)) : BothErgodic I S := by
  obtain ⟨r,_,_,hr⟩ := m.interval_result
  obtain ⟨u,_,_,hu⟩ := m.square_result
  exact ⟨⟨r,hr (smaller_ergodic d pair_pos m.geodesic E)⟩,⟨u,hu E⟩⟩

end Gases.General
