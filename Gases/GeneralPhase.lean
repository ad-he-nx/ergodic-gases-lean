module

public import Gases.GeneralMechanics

@[expose] public section
/-! Measurable isomorphisms of the quotients with the two physical phase
spaces. The corresponding trajectories solve the mechanical equations,
with the inward velocity convention at wall collisions. -/
noncomputable section
namespace Gases.General
open Set Real Surface ODE Topology MeasureTheory Filter Dynamics
open scoped NNReal ContDiff ENNReal

variable {F : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {k : ℝ} {N : ℕ}
    {Φ Ψ I S : ℝ → State → State}

open Pole hiding rotate
open Mechanics (norm2 polar polar_sq half rotate similarity momentum_energy)
open Cap (Path)
open Relation

lemma momentum_deck (d : Symmetric F) (k : ℝ) :
    Deck (momentum F k) := by
  constructor
  · intro z
    simp only [momentum,Prod.fst_add,Prod.snd_add,add_zero,d.x _]
  · intro z
    simp only [momentum,Prod.fst_add,Prod.snd_add,add_zero,d.y _]
  · intro z
    simp [momentum,Mechanics.polar]

lemma wall_deck (d : Symmetric F) :
    Deck (wallPhysical F) := by
  have m := momentum_deck d wallK
  constructor
  · intro z
    simp only [wallPhysical,m.x z]
    simp [Surface.px,fold_period,wallVel]
  · intro z
    simp only [wallPhysical,m.y z]
    simp [py,fold_period,wallVel]
  · intro z
    simp only [wallPhysical,m.dir z]
    simp

lemma wallObs_proj (d : Symmetric F) (p : State) :
    wallObs F (proj 1 p) = wallPhysical F p :=
  (wall_deck d).compatible (takeState_proj _)

lemma squareObs_proj (d : Symmetric F) (Q : Point) (p : State) (a : Center) :
    squareObs F Q (proj 2 p,a) = squarePhysical F Q p a := by
  simp only [squareObs,squarePhysical,positions,offset_compatible (takeState_proj _),
    (momentum_deck d pairK).compatible (takeState_proj _)]

lemma wallObs_resp (d : Symmetric F) (x y : Bundle 1) (h : ReflectRel x y) :
    wallObs F x = wallObs F y := by
  cases h with
  | horizontal p =>
    rw [wallObs_proj d,wallObs_proj d,wallPhysical,wallPhysical,(reflected_momenta d wallK p).1]
    simp only [mirrorX,fold_even,wallVel_flip]
  | vertical p =>
    rw [wallObs_proj d,wallObs_proj d,wallPhysical,wallPhysical,(reflected_momenta d wallK p).2]
    simp only [mirrorY,fold_even,wallVel_flip]

lemma squareObs_resp (d : Symmetric F) (Q : Point) (x y : Bundle 2 × Center)
    (h : TranslateRel x y) :
    squareObs F Q x = squareObs F Q y := by
  cases h with
  | step p a i =>
    obtain ⟨u,v⟩ := square_identification d p a i
    rw [squareObs_proj d,squareObs_proj d,squarePhysical,squarePhysical,u,v]

def wallProject (d : Symmetric F) : IntervalSpace → Point × Point :=
  Quotient.lift (wallObs F) (through_eqv (wallObs_resp d))

def squareProject (d : Symmetric F) (Q : Point) : SquareSpace → (Center × Center) × (Point × Point) :=
  Quotient.lift (squareObs F Q) (through_eqv (squareObs_resp d Q))

lemma wallProject_mk (d : Symmetric F) (p : State) :
    wallProject d (identify ReflectRel (proj 1 p)) = wallPhysical F p :=
  wallObs_proj d _

lemma squareProject_mk (d : Symmetric F) (Q : Point) (p : State) (a : Center) :
    squareProject d Q (identify TranslateRel (proj 2 p,a)) = squarePhysical F Q p a :=
  squareObs_proj d _ _ _

lemma wallProject_measurable (d : Symmetric F) : Measurable (wallProject d) :=
  fun _ hs => ((wallPhysical_meas d.smooth).comp takeState_meas) hs

local instance fiberUnitPos : Fact (0 < (1:ℝ)) := ⟨by positivity⟩
lemma squareProject_measurable (d : Symmetric F) (Q : Point) :
    Measurable (squareProject d Q) :=
  by
    have hc := squarePhysical_cont d.smooth Q
    have hm := ((hc.fst.fst.measurable.prodMk hc.fst.snd.measurable).prodMk hc.snd.measurable)
    exact fun _ hs => (hm.comp ((takeState_meas.comp measurable_fst).prodMk measurable_snd)) hs

lemma align_interval (d : Symmetric F) (p : State) :
    ∃ q : State, wallClass p = wallClass q ∧
      (q.1.1 : AddCircle (side 1)) = ((wallPhysical F p).1.1 : AddCircle (side 1)) ∧
      (q.1.2 : AddCircle (side 1)) = ((wallPhysical F p).1.2 : AddCircle (side 1)) ∧
      momentum F wallK q = (wallPhysical F p).2 := by
  let m := momentum F wallK
  have H (q : State) : m (mirrorX q) = (-(m q).1,(m q).2) := (reflected_momenta d _ q).1
  have K (q : State) : m (mirrorY q) = ((m q).1,-(m q).2) := (reflected_momenta d _ q).2
  rcases wallVel_choice p.1.1 (m p).1 with ⟨x,hx⟩|⟨x,hx⟩ <;>
    rcases wallVel_choice p.1.2 (m p).2 with ⟨y,hy⟩|⟨y,hy⟩
  · exact ⟨p,rfl,x,y,Prod.ext hx hy⟩
  · exact ⟨mirrorY p,(flip_y p).symm,x,y,(K p).trans (Prod.ext hx hy)⟩
  · exact ⟨mirrorX p,(flip_x p).symm,x,y,(H p).trans (Prod.ext hx hy)⟩
  · refine ⟨mirrorX (mirrorY p),((flip_x _).trans (flip_y _)).symm,x,y,?_⟩
    exact (H (mirrorY p)).trans (by rw [K]; exact Prod.ext hx hy)

lemma wallProject_right (d : Symmetric F) (z : Point × Point)
    (hz : z ∈ intervalShell (V F)) : wallProject d (wallRestore z) = z := by
  obtain ⟨hx,hy,hu,hv,he⟩ := hz
  have H : norm2 z.2 = amplitude wallK (asMap F z.1)^2 := by
    rw [amplitude,div_pow,←exp_sq,show wallK^2 = 1/2 by
      exact sq_sqrt (by norm_num)]
    change _ = A F z.1.1 z.1.2 / _
    have := total_potential F z.1.1 z.1.2
    linarith
  have eq : momentum F wallK (wallLift z) = z.2 :=
    recover_polar _ H (div_pos (exp_pos _) wall_pos)
  rw [wallRestore,wallClass,wallProject_mk,wallPhysical,eq]
  simp only [wallLift,fold_id hx,fold_id hy,wallVel_id hx hu,wallVel_id hy hv]

lemma restore_wall (d : Symmetric F) (p : State) :
    wallRestore (wallPhysical F p) = wallClass p := by
  let z := wallPhysical F p
  obtain ⟨q,hq,hx,hy,hm⟩ := align_interval d p
  have ha : (q.2 : AddCircle (2*π)) = (phaseArg z.2 : AddCircle (2*π)) := by
    have H : norm2 z.2 = amplitude wallK (asMap F q.1)^2 := by
      unfold z
      rw [← hm,momentum,polar_sq]
    have pos := div_pos (exp_pos (asMap F q.1)) wall_pos
    exact angle_unique pos pos (hm.trans (recover_polar z.2 H pos).symm)
  have he : proj 1 q = proj 1 (wallLift z) := Prod.ext (Prod.ext hx hy) ha
  change wallClass (wallLift z) = _
  rw [hq]
  exact congrArg (identify ReflectRel) he.symm

lemma wallProject_left (d : Symmetric F) (x : IntervalSpace) :
    wallRestore (wallProject d x) = x := by
  refine Quotient.inductionOn x (fun y => ?_)
  obtain ⟨p,rfl⟩ := proj_onto 1 y
  change wallRestore (wallProject d (identify ReflectRel (proj 1 p))) = _
  rw [wallProject_mk]
  exact restore_wall d p


lemma wallProject_mem (d : Symmetric F) (x : IntervalSpace) :
    wallProject d x ∈ intervalShell (V F) := by
  refine Quotient.inductionOn x (fun y => ?_)
  obtain ⟨p,rfl⟩ := proj_onto 1 y
  change wallProject d (identify ReflectRel (proj 1 p)) ∈ _
  rw [wallProject_mk]
  let z := wallPhysical F p
  refine ⟨fold_range _,fold_range _,wallVel_inward _ _,wallVel_inward _ _,?_⟩
  obtain ⟨q,_,hx,hy,hm⟩ := align_interval d p
  have deck : Deck (fun q : State => asMap F q.1) :=
    ⟨fun z => d.x z.1,fun z => d.y z.1,fun z => by simp⟩
  have H := deck.compatible (show proj 1 q = proj 1 (z.1,q.2) from
    Prod.ext (Prod.ext hx hy) rfl)
  have he : norm2 z.2 = 2*A F z.1.1 z.1.2 := by
    change norm2 z.2 = 2*exp (2*asMap F z.1)
    rw [show z.2 = _ from hm.symm,momentum,polar_sq,amplitude,H,div_pow,exp_sq,
      show wallK^2 = 1/2 by exact sq_sqrt (by norm_num)]
    ring
  change norm2 z.2 / 2 + W z.1.1 + W z.1.2 + V F z.1.1 z.1.2 = 0
  linarith [total_potential F z.1.1 z.1.2]

theorem wallProject_injective (d : Symmetric F) : Function.Injective (wallProject d) :=
  Function.LeftInverse.injective (wallProject_left d)

def intervalEquiv (d : Symmetric F) : IntervalSpace ≃ᵐ intervalShell (V F) where
  toFun x := ⟨wallProject d x,wallProject_mem d x⟩
  invFun x := wallRestore x.1
  left_inv := wallProject_left d
  right_inv x := Subtype.ext (wallProject_right d x.1 x.2)
  measurable_toFun := (wallProject_measurable d).subtype_mk
  measurable_invFun := wallRestore_meas.comp measurable_subtype_coe

lemma U_desc_positions (d : Symmetric F) (p : State) (a : Center) :
    U_desc (U F) (positions p a) = - A F p.1.1 p.1.2 := by
  have h := (projectRel_displacement (positions p a).1 (positions p a).2).trans (positions_sub p a)
  obtain ⟨n,m,hx,hy⟩ := projectRel_eq h
  have x (w : ℝ) : Function.Periodic (fun z => U F z w) π := fun z => U_period d z w
  have y (z : ℝ) : Function.Periodic (U F z) π := U_period₂ d z
  rw [U_desc,hx,hy,(y _).zsmul m _]
  have h₁ := (x (relPos p).2).zsmul n (relPos p).1
  refine h₁.trans ?_
  rw [U,show (relPos p).1 + (relPos p).2 = p.1.1 by simp only [relPos]; ring,
    show (relPos p).1 - (relPos p).2 = p.1.2 by simp only [relPos]; ring]

theorem squareProject_injective (d : Symmetric F) (Q : Point) :
    Function.Injective (squareProject d Q) := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun ⟨u,a⟩ ⟨w,b⟩ => ?_)
  obtain ⟨p,rfl⟩ := proj_onto 2 u
  obtain ⟨q,rfl⟩ := proj_onto 2 w
  change squareProject d Q (identify TranslateRel (proj 2 p,a)) =
    squareProject d Q (identify TranslateRel (proj 2 q,b)) → _
  rw [squareProject_mk,squareProject_mk]
  exact squarePhysical_fiber

lemma square_amp (F : ℝ → ℝ → ℝ) (p : State) :
    amplitude pairK (asMap F p.1)^2 = A F p.1.1 p.1.2/2 := by
  rw [amplitude,div_pow,←exp_sq,show pairK^2 = 2 by exact sq_sqrt (by norm_num)]
  rfl

lemma squarePhysical_mem (d : Symmetric F) (Q : Point) (p : State) (a : Center) :
    squarePhysical F Q p a ∈ squareShell (U F) Q := by
  let m := rotate (momentum F pairK p)
  refine ⟨total_mom Q m,?_⟩
  change (norm2 (half Q + m) + norm2 (half Q - m)) / 2 + U_desc _ (positions p a) = _
  refine Eq.trans ((momentum_energy _ _ _).mpr ?_) (congrArg (fun z => norm2 z / 4) (total_mom Q m))
  rw [relative_mom,U_desc_positions d]
  unfold m
  rw [similarity,momentum,polar_sq,square_amp]
  ring

lemma squareProject_mem (d : Symmetric F) (Q : Point) (x : SquareSpace) :
    squareProject d Q x ∈ squareShell (U F) Q := by
  refine Quotient.inductionOn x (fun ⟨y,a⟩ => ?_)
  obtain ⟨p,rfl⟩ := proj_onto 2 y
  change squareProject d Q (identify TranslateRel (proj 2 p,a)) ∈ _
  rw [squareProject_mk]
  exact squarePhysical_mem d Q p a

lemma squareProject_right (d : Symmetric F) (Q : Point) (z : SquarePhase)
    (hz : z ∈ squareShell (U F) Q) : squareProject d Q (squareRestore z) = z := by
  obtain ⟨ho,hu⟩ := hz
  let m := half (z.2.1-z.2.2)
  let p := squareLift z
  let a := z.1.1-offsetPair p
  have hp : positions p a = z.1 := positions_eq_of_rel _ _ (relPos_rotate _ _)
  have he : norm2 m = A F p.1.1 p.1.2 := by
    rw [←ho,momentum_energy,← hp,U_desc_positions d] at hu
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hu)
  have hm : norm2 (half (rotate m)) = amplitude pairK (asMap F p.1)^2 := by
    rw [square_amp,←he]
    simp only [half,norm2,rotate]
    ring
  have h : momentum F pairK p = half (rotate m) :=
    recover_polar _ hm (div_pos (exp_pos _) pair_pos)
  rw [squareRestore,squareClass,squareProject_mk,squarePhysical]
  change (positions p a,half Q + rotate (momentum _ _ p),half Q - rotate (momentum _ _ p)) = _
  rw [hp,h,rerotate,← ho]
  exact Prod.ext rfl (recover_mom _ _)

lemma squareProject_left (d : Symmetric F) (Q : Point) (x : SquareSpace) :
    squareRestore (squareProject d Q x) = x :=
  squareProject_injective d Q (squareProject_right d Q _ (squareProject_mem d Q _))

def squareEquiv (d : Symmetric F) (Q : Point) : SquareSpace ≃ᵐ squareShell (U F) Q where
  toFun x := ⟨squareProject d Q x,squareProject_mem d Q x⟩
  invFun x := squareRestore x.1
  left_inv := squareProject_left d Q
  right_inv x := Subtype.ext (squareProject_right d Q x.1 x.2)
  measurable_toFun := (squareProject_measurable d Q).subtype_mk
  measurable_invFun := squareRestore_meas.comp measurable_subtype_coe

lemma wall_move (d : Symmetric F) (g : Mech F wallK Φ) (p : State) (s : ℝ) :
    wallProject d ((reflection_respects d g).flow s (wallClass p)) =
      wallPhysical F (Φ s p) := by
  rw [wallClass,Respects.flow_mk,proj_flow (deck_vector d _) g,wallProject_mk]


/-- Almost every physical orbit avoids both simultaneous reflections and
grazing contacts for all positive and negative times. -/
theorem regular_wall_ae (d : Symmetric F) (g : Mech F wallK Φ) :
    ∀ᵐ x ∂intervalMeasure, ∀ s, regularWallState
      (wallProject d ((reflection_respects d g).flow s x)) := by
  let A : IntervalSpace → Prop :=
    fun x => ∀ s, regularWallState (wallProject d ((reflection_respects d g).flow s x))
  have lift (p : State) : A (wallClass p) ↔ ∀ s, goodLift (Φ s p) := by
    simp only [A,wall_move d g,regularWallState_iff]
  have hA : MeasurableSet {y | A (identify ReflectRel y)} := by
    have e : {y | A (identify ReflectRel y)} =
        (takeState (N := 1)) ⁻¹' {p | ∀ s, goodLift (Φ s p)} := by
      ext y
      exact (show A (identify ReflectRel y) ↔ ∀ s, goodLift (Φ s (takeState y)) by
        rw [← lift,wallClass,takeState_proj])
    rw [e]
    exact takeState_meas (goodLift_meas g)
  have m : MeasurableSet {x | A x} := hA
  have smooth := vector_smooth d.smooth (physical_smooth wallK)
  have T := tangent_flow (deck_vector d _) smooth g
  apply (ae_map_iff (identify_meas ReflectRel).aemeasurable m).mpr
  apply Measure.ae_smul_measure
  apply (ae_map_iff (proj_cont 1).measurable.aemeasurable hA).mpr
  exact ae_restrict_of_ae ((goodLift_ae T smooth.continuous).mono (fun p h => (lift p).mpr h))

def wallPath (d : Symmetric F) (g : Mech F wallK Φ) (x : IntervalSpace) :
    Path where
  x s := (wallProject d ((reflection_respects d g).flow s x)).1.1
  y s := (wallProject d ((reflection_respects d g).flow s x)).1.2
  u s := (wallProject d ((reflection_respects d g).flow s x)).2.1
  v s := (wallProject d ((reflection_respects d g).flow s x)).2.2

lemma fold_wallPath (d : Symmetric F) (g : Mech F wallK Φ) (p : State) :
    wallPath d g (wallClass p) = foldedPath (unfoldInterval F Φ p) := by
  unfold wallPath
  simp only [wall_move d g]
  rfl

lemma wall_based (d : Symmetric F) (g : Mech F wallK Φ) (x : IntervalSpace)
    (s : ℝ) :
    let q := wallPath d g x
    ∃ r : Path, Hamilton (fun a b => -(W a + W b + V F a b)) (1/2) r s ∧
      q = foldedPath r ∧ q.x s = r.x s ∧ q.y s = r.y s ∧ q.u s = r.u s ∧ q.v s = r.v s := by
  let a := (reflection_respects d g).flow
  let z := wallProject d (a s x)
  let p := Φ (-s) (wallLift z)
  have he : Φ s p = wallLift z := by simp [p,g.action,g.start]
  have hx : wallClass p = x := by
    have H : wallClass p = a (-s) (wallRestore z) := by
      unfold a wallRestore wallClass p
      rw [Respects.flow_mk,proj_flow (deck_vector d _) g]
    rw [H]
    unfold z a
    rw [wallProject_left,Respects.flow_add,neg_add_cancel,Respects.flow_zero]
  let r := unfoldInterval F Φ p
  have hm : momentum F wallK (wallLift z) = z.2 := by
    have hz : z ∈ intervalShell (V F) := wallProject_mem d _
    have E : Mechanics.norm2 z.2 = amplitude wallK (asMap F z.1)^2 := by
      rw [amplitude,div_pow,←exp_sq,show wallK^2 = 1/2 by exact sq_sqrt (by norm_num)]
      change _ = A F z.1.1 z.1.2 / _
      linarith [hz.2.2.2.2,total_potential F z.1.1 z.1.2]
    exact recover_polar _ E (div_pos (exp_pos _) wall_pos)
  refine ⟨r,unfolded_hamilton d g p s,?_,?_,?_,?_,?_⟩
  · rw [←hx,fold_wallPath]
  · change z.1.1 = (Φ s p).1.1
    rw [he]; rfl
  · change z.1.2 = (Φ s p).1.2
    rw [he]; rfl
  · change z.2.1 = (momentum F wallK (Φ s p)).1
    rw [he,hm]
  · change z.2.2 = (momentum F wallK (Φ s p)).2
    rw [he,hm]

theorem physical_reflections (d : Symmetric F) (g : Mech F wallK Φ)
    (x : IntervalSpace) (s : ℝ) :
    let q := wallPath d g x
    reflectionLaw q.x q.u s ∧ reflectionLaw q.y q.v s := by
  obtain ⟨r,h,e,hx,hy,hu,hv⟩ := wall_based d g x s
  dsimp only
  rw [e] at hx hy hu hv ⊢
  have dx : HasDerivAt r.x (r.u s) s := by simpa using! h.dx
  have dy : HasDerivAt r.y (r.v s) s := by simpa using! h.dy
  exact ⟨fold_law dx h.du.continuousAt hx hu,fold_law dy h.dv.continuousAt hy hv⟩

theorem physical_interior (d : Symmetric F) (g : Mech F wallK Φ)
    (x : IntervalSpace) (s : ℝ) :
    let q := wallPath d g x
    ¬atWall (q.x s) → ¬atWall (q.y s) →
      Hamilton (fun a b => -(W a + W b + V F a b)) (1/2) q s := by
  obtain ⟨r,h,e,hx,hy,hu,hv⟩ := wall_based d g x s
  dsimp only
  intro bx by'
  rw [e] at hx hy hu hv bx by' ⊢
  obtain ⟨ex,eu⟩ := interior_lift (m := r.u) h.dx.continuousAt bx hx
  obtain ⟨ey,ev⟩ := interior_lift (m := r.v) h.dy.continuousAt by' hy
  constructor
  · rw [hu]; exact h.dx.congr_of_eventuallyEq ex
  · rw [hv]; exact h.dy.congr_of_eventuallyEq ey
  · rw [hx,hy]; exact h.du.congr_of_eventuallyEq eu
  · rw [hx,hy]; exact h.dv.congr_of_eventuallyEq ev
  · rw [hx,hy,Cap.Path.w,hu,hv]; exact h.energy

theorem physical_finite_contacts (d : Symmetric F) (g : Mech F wallK Φ) :
    ∀ᵐ x ∂intervalMeasure, ∀ K : Set ℝ, IsCompact K →
      (K ∩ {s | atWall ((wallPath d g x).x s) ∨ atWall ((wallPath d g x).y s)}).Finite := by
  filter_upwards [regular_wall_ae d g] with x hx K c
  let p := wallLift (wallProject d x)
  have he : x = wallClass p := (wallProject_left d x).symm
  let q := unfoldInterval F Φ p
  have H (s : ℝ) : (atWall ((foldedPath q).x s) →
      ¬atWall ((foldedPath q).y s) ∧ (foldedPath q).u s ≠ 0) ∧
      (atWall ((foldedPath q).y s) → (foldedPath q).v s ≠ 0) := by
    have h := hx s
    rw [he,wall_move d g] at h
    exact h
  have hx' (s : ℝ) : HasDerivAt q.x (q.u s) s := by
    simpa only [show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] using! (unfolded_hamilton d g p s).dx
  have hy' (s : ℝ) : HasDerivAt q.y (q.v s) s := by
    simpa only [show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] using! (unfolded_hamilton d g p s).dy
  have X := finite_contacts hx' (fun s hs => ((H s).1 hs).2) c
  have Y := finite_contacts hy' (fun s hs => (H s).2 hs) c
  rw [he,fold_wallPath]
  exact ((X.union Y).subset fun s hs => hs.2.elim
    (fun h => Or.inl ⟨hs.1,h⟩) (fun h => Or.inr ⟨hs.1,h⟩))

theorem physical_particles (d : Symmetric F) (g : Mech F pairK S)
    (Q : Momentum) (x : SquareSpace) : ∃ p q : Path, ∀ s,
      PairMotion (U F) (Q 0,Q 1) p q s ∧
      particleView p q s = squareProject d (Q 0,Q 1) ((translation_respects d g Q).flow s x) := by
  refine Quotient.inductionOn x (fun ⟨y,b⟩ => ?_)
  obtain ⟨p,rfl⟩ := proj_onto 2 y
  let a := displacement b 0
  have ha : projectRel a = b := by unfold a; rw [projectRel_displacement,sub_zero]
  let r := relativeSquare F S p
  refine ⟨particle a (Q 0,Q 1) r 1,particle a (Q 0,Q 1) r (-1),
    fun s => ⟨square_particles d g p a _ s,?_⟩⟩
  change _ = squareProject d (Q 0,Q 1)
    ((translation_respects d g Q).flow s (identify TranslateRel (proj 2 p,b)))
  rw [Respects.flow_mk,productAction]
  dsimp only
  rw [proj_flow (deck_vector d _) g,squareProject_mk]
  exact (particle_identification (F := F) (S := S) a Q p s).trans (by rw [ha])

end Gases.General
