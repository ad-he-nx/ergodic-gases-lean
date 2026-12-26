module

public import Gases.Models

public import Gases.FiberDisplacement
public import Gases.FiberPolar

@[expose] public section
/-! Classification of fibers in the square model. The relative coordinates
recover the translated lattice point. The first particle then recovers
the center, and the momenta recover the angle. -/
noncomputable section
namespace Gases.Surface
open Set Real ODE Topology MeasureTheory Dynamics Relation
open Pole hiding rotate
open Mechanics (norm2 polar polar_sq half rotate similarity momentum_energy)

variable {P F : ℝ → ℝ → ℝ} {e t : ℝ}

def squareClass (x : State × Center) := identify TranslateRel (proj 2 x.1,x.2)

def transVec (i : Fin 2) : State × Center := ((shift i,0),halfTurn i)

lemma squareClass_period (i : Fin 2) : Function.Periodic squareClass (transVec i) := fun z =>
  (Quotient.sound (s := EqvGen.setoid TranslateRel) (EqvGen.rel _ _ (.step z.1 z.2 i))).symm

lemma positions_period (i : Fin 2) :
    Function.Periodic (fun z : State × Center => positions z.1 z.2) (transVec i) :=
  fun z => shift_positions z.1 z.2 i

lemma positions_fiber {p q : State} {a b : Center} (h : positions p a = positions q b)
    (θ : (p.2 : AddCircle (2*π)) = (q.2 : AddCircle (2*π))) :
    squareClass (p,a) = squareClass (q,b) := by
  have he : projectRel (relPos q) = projectRel (relPos p) := by
    rw [←positions_sub p a,←positions_sub q b,h]
  obtain ⟨n,m,hx,hy⟩ := projectRel_eq he
  let v : State × Center := n • transVec 0 + m • transVec 1
  let r := (p,a)+v
  have hr : r.1.1 = q.1 := by
    simp only [relPos,zsmul_eq_mul] at hx hy
    ext <;> simp [r,v,transVec,shift,dxπ,dyπ,zsmul_eq_mul] <;> linarith
  have ha : r.1.2 = p.2 := by simp [r,v,transVec]
  have hp : proj 2 r.1 = proj 2 q := by
    simp only [proj,hr,ha,θ]
  have hpos : positions r.1 r.2 = positions q b :=
    (((positions_period 0).zsmul n).add_period ((positions_period 1).zsmul m) (p,a)).trans h
  have hb : r.2 = b := by
    have H : r.2 + offsetPair r.1 = b + offsetPair q := congrArg Prod.fst hpos
    rw [offset_compatible hp] at H
    exact add_right_cancel H
  have e : squareClass r = squareClass (p,a) :=
    ((squareClass_period 0).zsmul n).add_period ((squareClass_period 1).zsmul m) (p,a)
  rw [← e,squareClass,squareClass,hp,hb]

lemma unrotate (p : Point) : half (rotate (rotate p)) = p := by
  ext <;> simp only [half,rotate] <;> ring

lemma rerotate (p : Point) : rotate (half (rotate p)) = p := by
  ext <;> simp only [half,rotate] <;> ring

lemma squarePhysical_fiber {Q : Point} {p q : State} {a b : Center}
    (h : squarePhysical F Q p a = squarePhysical F Q q b) :
    squareClass (p,a) = squareClass (q,b) := by
  have e : half Q + rotate (momentum F pairK p) = half Q + rotate (momentum F pairK q) :=
    congrArg (fun z => z.2.1) h
  have m := congrArg (fun z => half (rotate z)) (add_left_cancel e)
  simp only [unrotate] at m
  exact positions_fiber (congrArg Prod.fst h) (momentum_angle pair_pos m)

theorem squareProject_injective (d : Data P t e) (Q : Point) :
    Function.Injective (squareProject d Q) := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun ⟨u,a⟩ ⟨w,b⟩ => ?_)
  obtain ⟨p,rfl⟩ := proj_onto 2 u
  obtain ⟨q,rfl⟩ := proj_onto 2 w
  change squareProject d Q (identify TranslateRel (proj 2 p,a)) =
    squareProject d Q (identify TranslateRel (proj 2 q,b)) → _
  rw [squareProject_mk,squareProject_mk]
  exact squarePhysical_fiber

lemma total_mom (Q m : Point) : half Q + m + (half Q - m) = Q := by
  ext <;> simp [half]

lemma relative_mom (Q m : Point) : half ((half Q + m) - (half Q - m)) = m := by
  ext <;> simp [half]

lemma recover_mom (r s : Point) :
    (half (r+s) + half (r-s),half (r+s) - half (r-s)) = (r,s) := by
  ext <;> simp [half] <;> ring

lemma square_amp (P : ℝ → ℝ → ℝ) (e t : ℝ) (p : State) :
    amplitude pairK (asMap (metricLog P t e) p.1)^2 = A P t e p.1.1 p.1.2/2 := by
  rw [amplitude,div_pow,←exp_sq,show pairK^2 = 2 by exact sq_sqrt (by norm_num)]
  rfl

lemma squarePhysical_mem (d : Data P t e) (Q : Point) (p : State) (a : Center) :
    squarePhysical (metricLog P t e) Q p a ∈ squareShell (U P t e) Q := by
  let m := rotate (momentum (metricLog P t e) pairK p)
  refine ⟨total_mom Q m,?_⟩
  change (norm2 (half Q + m) + norm2 (half Q - m)) / 2 + U_desc _ (positions p a) = _
  refine Eq.trans ((momentum_energy _ _ _).mpr ?_) (congrArg (fun z => norm2 z / 4) (total_mom Q m))
  rw [relative_mom,U_desc_positions d]
  unfold m
  rw [similarity,momentum,polar_sq,square_amp]
  ring

lemma squareProject_mem (d : Data P t e) (Q : Point) (x : SquareSpace) :
    squareProject d Q x ∈ squareShell (U P t e) Q := by
  refine Quotient.inductionOn x (fun ⟨y,a⟩ => ?_)
  obtain ⟨p,rfl⟩ := proj_onto 2 y
  change squareProject d Q (identify TranslateRel (proj 2 p,a)) ∈ _
  rw [squareProject_mk]
  exact squarePhysical_mem d Q p a

def squareLift (z : SquarePhase) : State :=
  (rotate (displacement z.1.1 z.1.2),phaseArg (half (rotate (half (z.2.1-z.2.2)))))

def squareRestore (z : SquarePhase) : SquareSpace :=
  squareClass (squareLift z,z.1.1-offsetPair (squareLift z))

lemma squareLift_meas : Measurable squareLift := by
  have hr : Continuous rotate := by unfold rotate; fun_prop
  have hh : Continuous half := by unfold half; fun_prop
  have hv : Measurable (fun z : SquarePhase => z.2.1-z.2.2) := measurable_snd.fst.sub measurable_snd.snd
  exact (hr.measurable.comp (displacement_meas.comp measurable_fst)).prodMk
    (phaseArg_meas.comp (hh.measurable.comp (hr.measurable.comp (hh.measurable.comp hv))))

lemma squareRestore_meas : Measurable squareRestore := by
  have ha : Measurable (fun z : SquarePhase => z.1.1-offsetPair (squareLift z)) :=
    measurable_fst.fst.sub (offset_cont.measurable.comp squareLift_meas)
  exact (identify_meas _).comp (((proj_cont 2).measurable.comp squareLift_meas).prodMk ha)

lemma squareProject_right (d : Data P t e) (Q : Point) (z : SquarePhase)
    (hz : z ∈ squareShell (U P t e) Q) : squareProject d Q (squareRestore z) = z := by
  obtain ⟨ho,hu⟩ := hz
  let m := half (z.2.1-z.2.2)
  let p := squareLift z
  let a := z.1.1-offsetPair p
  have hp : positions p a = z.1 := positions_eq_of_rel _ _ (relPos_rotate _ _)
  have he : norm2 m = A P t e p.1.1 p.1.2 := by
    rw [←ho,momentum_energy,← hp,U_desc_positions d] at hu
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hu)
  have hm : norm2 (half (rotate m)) = amplitude pairK (asMap (metricLog P t e) p.1)^2 := by
    rw [square_amp,←he]
    simp only [half,norm2,rotate]
    ring
  have h : momentum (metricLog P t e) pairK p = half (rotate m) :=
    recover_polar _ hm (div_pos (exp_pos _) pair_pos)
  rw [squareRestore,squareClass,squareProject_mk,squarePhysical]
  change (positions p a,half Q + rotate (momentum _ _ p),half Q - rotate (momentum _ _ p)) = _
  rw [hp,h,rerotate,← ho]
  exact Prod.ext rfl (recover_mom _ _)

lemma squareProject_left (d : Data P t e) (Q : Point) (x : SquareSpace) :
    squareRestore (squareProject d Q x) = x :=
  squareProject_injective d Q (squareProject_right d Q _ (squareProject_mem d Q _))

def squareEquiv (d : Data P t e) (Q : Point) : SquareSpace ≃ᵐ squareShell (U P t e) Q where
  toFun x := ⟨squareProject d Q x,squareProject_mem d Q x⟩
  invFun x := squareRestore x.1
  left_inv := squareProject_left d Q
  right_inv x := Subtype.ext (squareProject_right d Q x.1 x.2)
  measurable_toFun := (squareProject_measurable d Q).subtype_mk
  measurable_invFun := squareRestore_meas.comp measurable_subtype_coe

end Gases.Surface
