module

public import Gases.Models

public import Gases.Particles
public import Gases.Walls

@[expose] public section
/-! Physical observation maps for the interval and square quotients. The
velocity at a wall is the one-sided velocity immediately after reflection.
Square position coordinates are normalized by π. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Dynamics Relation

def wallVel (x v : ℝ) :=
  if 0 < sin x then v else if sin x < 0 then -v else cos x * |v|

def wallPhysical (F : ℝ → ℝ → ℝ) (p : State) : Point × Point :=
  let m := momentum F wallK p
  ((wallFold p.1.1,wallFold p.1.2),(wallVel p.1.1 m.1,wallVel p.1.2 m.2))

def squarePhysical (F : ℝ → ℝ → ℝ) (Q : Point) (p : State) (a : Center) :
    (Center × Center) × (Point × Point) :=
  let m := Mechanics.rotate (momentum F pairK p)
  (positions p a, (Mechanics.half Q + m, Mechanics.half Q - m))

lemma momentum_cont {F : ℝ → ℝ → ℝ} (h : Smooth₂ F) (k : ℝ) :
    Continuous (momentum F k) := by
  have hc : Continuous (fun p : State => asMap F p.1) :=
    (show Continuous (asMap F) from h.continuous).comp continuous_fst
  unfold momentum Mechanics.polar amplitude
  fun_prop

lemma wallVel_meas : Measurable (fun z : Point => wallVel z.1 z.2) := by
  unfold wallVel
  apply Measurable.ite (measurableSet_lt measurable_const (Real.measurable_sin.comp measurable_fst))
    measurable_snd
  apply Measurable.ite (measurableSet_lt (Real.measurable_sin.comp measurable_fst) measurable_const)
    measurable_snd.neg
  exact (Real.measurable_cos.comp measurable_fst).mul (continuous_abs.measurable.comp measurable_snd)

private def wallView (z : State × Point) :=
  ((wallFold z.1.1.1,wallFold z.1.1.2),(wallVel z.1.1.1 z.2.1,wallVel z.1.1.2 z.2.2))

private lemma wallView_generic (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable (fun z : Point => g z.1 z.2)) :
    Measurable (fun z : State × Point =>
      ((f z.1.1.1,f z.1.1.2),(g z.1.1.1 z.2.1,g z.1.1.2 z.2.2))) := by
  have x : Measurable (fun z : State × Point => z.1.1.1) := measurable_fst.fst.fst
  have y : Measurable (fun z : State × Point => z.1.1.2) := measurable_fst.fst.snd
  have a : Measurable (fun z : State × Point => z.2.1) := measurable_snd.fst
  have b : Measurable (fun z : State × Point => z.2.2) := measurable_snd.snd
  exact ((hf.comp x).prodMk (hf.comp y)).prodMk
    ((hg.comp (x.prodMk a)).prodMk (hg.comp (y.prodMk b)))

private lemma wallView_meas : Measurable wallView :=
  wallView_generic wallFold wallVel (continuous_arccos.comp continuous_cos).measurable wallVel_meas

lemma wallPhysical_meas {F : ℝ → ℝ → ℝ} (h : Smooth₂ F) : Measurable (wallPhysical F) := by
  change Measurable (wallView ∘ (fun p : State => (p,momentum F wallK p)))
  exact wallView_meas.comp (measurable_id.prodMk (momentum_cont h _).measurable)
lemma offset_cont : Continuous offsetPair := by
  apply continuous_pi
  intro i
  simp only [offsetPair]
  split <;> exact (show Continuous (fun x : ℝ => (x : UnitAddCircle)) from
    QuotientAddGroup.continuous_mk).comp (by fun_prop)

lemma squarePhysical_cont {F : ℝ → ℝ → ℝ} (h : Smooth₂ F) (Q : Point) :
    Continuous (fun z : State × Center => squarePhysical F Q z.1 z.2) := by
  have hm : Continuous (fun z : State × Center => momentum F pairK z.1) :=
    (momentum_cont h pairK).comp continuous_fst
  have ho : Continuous (fun z : State × Center => offsetPair z.1) := offset_cont.comp continuous_fst
  have hr : Continuous (fun z : State × Center => Mechanics.rotate (momentum F pairK z.1)) :=
    (hm.fst.add hm.snd).prodMk (hm.fst.sub hm.snd)
  exact ((continuous_snd.add ho).prodMk (continuous_snd.sub ho)).prodMk
    ((continuous_const.add hr).prodMk (continuous_const.sub hr))

lemma wallVel_flip (x u : ℝ) : wallVel (-x) (-u) = wallVel x u := by
  rcases lt_trichotomy 0 (sin x) with h|h|h
  · simp [wallVel,h,h.not_gt]
  · simp [wallVel,← h]
  · simp [wallVel,h,h.not_gt]

variable {P F : ℝ → ℝ → ℝ} {e t : ℝ}
lemma momentum_deck (P : ℝ → ℝ → ℝ) (t e k : ℝ) :
    Deck (momentum (metricLog P t e) k) := by
  constructor
  · intro z
    simp only [momentum,Prod.fst_add,Prod.snd_add,add_zero,log_x P t e _]
  · intro z
    simp only [momentum,Prod.fst_add,Prod.snd_add,add_zero,log_y P t e _]
  · intro z
    simp [momentum,Mechanics.polar]

lemma wall_deck (P : ℝ → ℝ → ℝ) (t e : ℝ) :
    Deck (wallPhysical (metricLog P t e)) := by
  have m := momentum_deck P t e wallK
  constructor
  · intro z
    simp only [wallPhysical,m.x z]
    simp [px,fold_period,wallVel]
  · intro z
    simp only [wallPhysical,m.y z]
    simp [py,fold_period,wallVel]
  · intro z
    simp only [wallPhysical,m.dir z]
    simp

lemma offset_compatible {p q : State} (h : proj 2 p = proj 2 q) :
    offsetPair p = offsetPair q := by
  have rep {x y : ℝ} (h : (x : AddCircle (side 2)) = (y : AddCircle (side 2))) :
      ∃ n : ℤ, x = y + n*(4*π) := by
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (side 2) (x := x-y)).mp (by rw [AddCircle.coe_sub,h,sub_self])
    rw [zsmul_eq_mul,show side 2 = 4*π by simp [side]; ring] at hn
    exact ⟨n,by linarith⟩
  obtain ⟨a,ha⟩ := rep (congrArg (fun z => z.1.1) h)
  obtain ⟨b,hb⟩ := rep (congrArg (fun z => z.1.2) h)
  have one (n : ℤ) : ((n:ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨n,by simp⟩
  have hp := Real.pi_ne_zero
  ext i
  simp only [offsetPair,ha,hb]
  split
  · rw [show (q.1.1+a*(4*π)+(q.1.2+b*(4*π)))/(4*π) =
        (q.1.1+q.1.2)/(4*π) + a + b by field_simp; ring,
        AddCircle.coe_add,AddCircle.coe_add,one,one,add_zero,add_zero]
  · rw [show (q.1.1+a*(4*π)-(q.1.2+b*(4*π)))/(4*π) =
        (q.1.1-q.1.2)/(4*π) + a - b by field_simp; ring,
        AddCircle.coe_sub,AddCircle.coe_add,one,one,add_zero,sub_zero]

local instance fiberCircPos : Fact (0 < 2*π) := ⟨by positivity⟩

lemma takeCoord_meas {L : ℝ} [Fact (0 < L)] : Measurable (takeCoord (L := L)) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco L 0).measurable
@[simp] lemma takeCoord_proj {L : ℝ} [Fact (0 < L)] (x : AddCircle L) :
    (takeCoord x : AddCircle L) = x :=
  (AddCircle.measurableEquivIco L 0).symm_apply_apply x

def takeState {N : ℕ} [Fact (0 < side N)] (x : Bundle N) : State :=
  ((takeCoord x.1.1,takeCoord x.1.2),takeCoord x.2)
lemma takeState_meas {N : ℕ} [Fact (0 < side N)] : Measurable (takeState (N := N)) :=
  ((takeCoord_meas.comp measurable_fst.fst).prodMk
    (takeCoord_meas.comp measurable_fst.snd)).prodMk (takeCoord_meas.comp measurable_snd)
@[simp] lemma takeState_proj {N : ℕ} [Fact (0 < side N)] (x : Bundle N) :
    proj N (takeState x) = x := by simp [proj,takeState]

def wallObs (F : ℝ → ℝ → ℝ) (x : Bundle 1) := wallPhysical F (takeState x)
lemma wallObs_proj (P : ℝ → ℝ → ℝ) (t e : ℝ) (p : State) :
    wallObs (metricLog P t e) (proj 1 p) = wallPhysical (metricLog P t e) p :=
  (wall_deck P t e).compatible (takeState_proj _)

def squareObs (F : ℝ → ℝ → ℝ) (Q : Point) (x : Bundle 2 × Center) :=
  squarePhysical F Q (takeState x.1) x.2
lemma squareObs_proj (P : ℝ → ℝ → ℝ) (t e : ℝ) (Q : Point) (p : State) (a : Center) :
    squareObs (metricLog P t e) Q (proj 2 p,a) = squarePhysical (metricLog P t e) Q p a := by
  simp only [squareObs,squarePhysical,positions,offset_compatible (takeState_proj _),
    (momentum_deck P t e pairK).compatible (takeState_proj _)]

lemma wallObs_resp (d : Data P t e) (x y : Bundle 1) (h : ReflectRel x y) :
    wallObs (metricLog P t e) x = wallObs (metricLog P t e) y := by
  cases h with
  | horizontal p =>
    rw [wallObs_proj,wallObs_proj,wallPhysical,wallPhysical,(reflected_momenta d wallK p).1]
    simp only [mirrorX,fold_even,wallVel_flip]
  | vertical p =>
    rw [wallObs_proj,wallObs_proj,wallPhysical,wallPhysical,(reflected_momenta d wallK p).2]
    simp only [mirrorY,fold_even,wallVel_flip]

lemma squareObs_resp (d : Data P t e) (Q : Point) (x y : Bundle 2 × Center)
    (h : TranslateRel x y) :
    squareObs (metricLog P t e) Q x = squareObs (metricLog P t e) Q y := by
  cases h with
  | step p a i =>
    obtain ⟨u,v⟩ := square_identification d p a i
    rw [squareObs_proj,squareObs_proj,squarePhysical,squarePhysical,u,v]

lemma through_eqv {A B : Type*} {r : A → A → Prop} {f : A → B}
    (d : ∀ x y, r x y → f x = f y) (x y : A) (h : EqvGen r x y) : f x = f y := by
  induction h with
  | rel x y h => exact d x y h
  | refl => rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

def wallProject (d : Data P t e) : IntervalSpace → Point × Point :=
  Quotient.lift (wallObs (metricLog P t e)) (through_eqv (wallObs_resp d))

def squareProject (d : Data P t e) (Q : Point) : SquareSpace → (Center × Center) × (Point × Point) :=
  Quotient.lift (squareObs (metricLog P t e) Q) (through_eqv (squareObs_resp d Q))

lemma wallProject_mk (d : Data P t e) (p : State) :
    wallProject d (identify ReflectRel (proj 1 p)) = wallPhysical (metricLog P t e) p :=
  wallObs_proj _ _ _ _

lemma squareProject_mk (d : Data P t e) (Q : Point) (p : State) (a : Center) :
    squareProject d Q (identify TranslateRel (proj 2 p,a)) = squarePhysical (metricLog P t e) Q p a :=
  squareObs_proj _ _ _ _ _ _

lemma wallProject_measurable (d : Data P t e) : Measurable (wallProject d) :=
  fun _ hs => ((wallPhysical_meas (log_smooth d)).comp takeState_meas) hs

local instance fiberUnitPos : Fact (0 < (1:ℝ)) := ⟨by positivity⟩
lemma squareProject_measurable (d : Data P t e) (Q : Point) :
    Measurable (squareProject d Q) :=
  by
    have hc := squarePhysical_cont (log_smooth d) Q
    have hm := ((hc.fst.fst.measurable.prodMk hc.fst.snd.measurable).prodMk hc.snd.measurable)
    exact fun _ hs => (hm.comp ((takeState_meas.comp measurable_fst).prodMk measurable_snd)) hs

end Gases.Surface
