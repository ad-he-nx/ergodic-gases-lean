module

public import Gases.Models

public import Gases.GeneralPhase
public import Gases.DisintegrFlow

@[expose] public section
/-! Identification of the two physical probabilities by the Liouville
disintegrations and transport of the quotient actions. -/
noncomputable section
namespace Gases.General
open Set Real Surface ODE Topology MeasureTheory Filter Dynamics
open scoped NNReal ContDiff ENNReal

variable {F : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {k : ℝ} {N : ℕ}
    {Φ Ψ I S : ℝ → State → State}

open Pole hiding rotate
open Micro Mechanics Function

lemma intervalB_eq (F : ℝ → ℝ → ℝ) (q : Plane) :
    intervalB F q = A F q.1 q.2 := by rw [intervalB,total_potential,neg_neg]

lemma intervalB_pos (F : ℝ → ℝ → ℝ) (q : Plane) :
    0 < intervalB F q := by rw [intervalB_eq]; apply A_pos

lemma intervalB_meas (d : Symmetric F) : Measurable (intervalB F) := by
  rw [show intervalB F = asMap (A F) from funext (intervalB_eq F)]
  exact (A_smooth d).continuous.measurable

lemma sqrt_A (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    √(A F x y) = exp (F x y) := by
  rw [A,two_mul,exp_add,← sq,sqrt_sq (exp_pos _).le]

lemma wall_param (F : ℝ → ℝ → ℝ) (q : Plane)
    (hx : q.1 ∈ Ioo 0 π) (hy : q.2 ∈ Ioo 0 π) (θ : ℝ) :
    wallPhysical F (q,θ) = param (1/2) (intervalB F) 0 (q,θ) := by
  simp only [wallPhysical,fold_id (Ioo_subset_Icc_self hx),fold_id (Ioo_subset_Icc_self hy),
    wallVel,sin_pos_of_mem_Ioo hx,sin_pos_of_mem_Ioo hy,ite_true,momentum,amplitude,asMap,
    param,rH,intervalB_eq,zero_add,sqrt_div (A_pos _ _ _).le,sqrt_A,wallK]

def wallTest (F : ℝ → ℝ → ℝ) (f : Plane × Plane → ℝ≥0∞) (x y θ : ℝ) :=
  f (wallPhysical F ((x,y),θ))

lemma wallTest_period (d : Symmetric F) (f : Plane × Plane → ℝ≥0∞) (x y : ℝ) :
    Periodic (wallTest F f x y) (2*π) := by
  intro θ
  simpa only [Prod.mk_add_mk,Prod.mk_zero_zero,add_zero] using!
    congrArg f ((wall_deck d).dir ((x,y),θ))

lemma wallTest_reflectX (d : Symmetric F) (f : Plane × Plane → ℝ≥0∞) (x y : ℝ) :
    (∫⁻ θ, wallTest F f (2*π-x) y θ ∂angle) =
      ∫⁻ θ, wallTest F f x y θ ∂angle := by
  rw [← angle_reflect (wallTest_period d f (2*π-x) y) π]
  apply lintegral_congr
  intro θ
  have H := wallObs_resp d _ _ (ReflectRel.horizontal ((x,y),θ))
  rw [wallObs_proj d,wallObs_proj d] at H
  have J := (wall_deck d).x (mirrorX ((x,y),θ))
  simp only [Prod.mk_add_mk,mirrorX,Surface.px,add_zero,neg_add_eq_sub] at J
  exact congrArg f (J.trans H.symm)

lemma wallTest_reflectY (d : Symmetric F) (f : Plane × Plane → ℝ≥0∞) (x y : ℝ) :
    (∫⁻ θ, wallTest F f x (2*π-y) θ ∂angle) =
      ∫⁻ θ, wallTest F f x y θ ∂angle := by
  rw [← angle_reflect (wallTest_period d f x (2*π-y)) 0]
  apply lintegral_congr
  intro θ
  rw [zero_sub]
  have H := wallObs_resp d _ _ (ReflectRel.vertical ((x,y),θ))
  rw [wallObs_proj d,wallObs_proj d] at H
  have J := (wall_deck d).y (mirrorY ((x,y),θ))
  simp only [Prod.mk_add_mk,mirrorY,Surface.py,add_zero,neg_add_eq_sub] at J
  exact congrArg f (J.trans H.symm)

lemma wall_fold_integral (d : Symmetric F) (f : Plane × Plane → ℝ≥0∞) :
    (∫⁻ x, ∫⁻ y, ∫⁻ θ, wallTest F f x y θ ∂angle ∂angle ∂angle) =
      4 * ∫⁻ x, ∫⁻ y, ∫⁻ θ, f (param (1/2) (intervalB F) 0 ((x,y),θ))
        ∂angle ∂wallAxis ∂wallAxis := by
  have H (x : ℝ) :
      (∫⁻ y, ∫⁻ θ, wallTest F f (2*π-x) y θ ∂angle ∂angle) =
      ∫⁻ y, ∫⁻ θ, wallTest F f x y θ ∂angle ∂angle :=
    lintegral_congr (wallTest_reflectX d f x)
  rw [mirror_integral H]
  simp_rw [fun x => mirror_integral (g := fun y => ∫⁻ θ, wallTest F f x y θ ∂angle)
    (wallTest_reflectY d f x)]
  rw [lintegral_const_mul' _ _ (by norm_num),← mul_assoc,show (2:ℝ≥0∞)*2 = 4 by norm_num]
  apply congrArg (fun z : ℝ≥0∞ => 4*z)
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro x hx
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro y hy
  exact lintegral_congr (fun θ => congrArg f (wall_param F (x,y) hx hy θ))

theorem wall_raw (d : Symmetric F) :
    (spaceVol.restrict (box 1)).map (wallPhysical F) =
      (4 : ℝ≥0∞) • ((intervalBase.prod angle).map (param (1/2) (intervalB F) 0)) := by
  have hbox : spaceVol.restrict (box 1) = (angle.prod angle).prod angle := by
    rw [box_volume,side,one_smul,angle]
  have hw := wallPhysical_meas d.smooth
  have hp := param_meas (intervalB_meas d) (1/2) 0
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [hbox,lintegral_map hf hw,lintegral_smul_measure,smul_eq_mul,lintegral_map hf hp,
    box_integral (g := fun p => f (wallPhysical F p)) angle (hf.comp hw),
    intervalBase,box_integral (g := fun p => f (param (1/2) (intervalB F) 0 p))
      wallAxis (hf.comp hp)]
  exact wall_fold_integral d f

/-- The probability on physical states is the normalized Liouville shell.
In particular the convention at a point of reflection does not add wall mass. -/
theorem interval_microcanonical (d : Symmetric F) :
    intervalMeasure.map (wallProject d) =
      Dynamics.normalize (shell intervalBase (1/2) (intervalB F) 0) := by
  have hm := wallProject_measurable d
  have hi := identify_meas ReflectRel
  have hp := (proj_cont 1).measurable
  rw [intervalMeasure,factorVolume,Measure.map_map hm hi,normalize_map _ (hm.comp hi),
    flat,Measure.map_map (hm.comp hi) hp,
    show (wallProject d ∘ identify ReflectRel) ∘ proj 1 = wallPhysical F
      from funext (wallProject_mk d),wall_raw d,normalize_smul _ (by norm_num) (by norm_num),
    shell_zero _ _ (intervalB_pos F),normalize_coeff _ (by norm_num)]

theorem interval_disintegration (d : Symmetric F)
    {g : ℝ × (Plane × Plane) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a, g (energy (1/2) (intervalB F) a,a) ∂intervalBase.prod volume) =
      ∫⁻ E, ∫⁻ a, g (E,a) ∂shell intervalBase (1/2) (intervalB F) E :=
  disintegrate_joint (by norm_num) (intervalB_meas d) hg

lemma squareB_pos (F : ℝ → ℝ → ℝ) (q : Center × Center) :
    0 < squareB F q := by
  rw [squareB,U_desc,U,neg_neg]
  exact A_pos _ _ _

lemma squareB_meas (d : Symmetric F) : Measurable (squareB F) :=
  (U_desc_meas (U_smooth d)).neg

lemma square_param (d : Symmetric F) (Q : Plane) (q : Plane) (s : Center) (θ : ℝ) :
    squarePhysical F Q (q,θ) s =
      pairParam Q (squareB F) (imagePos (q,s),π/4-θ) := by
  have h : squareB F (imagePos (q,s)) = A F q.1 q.2 := by
    rw [squareB,imagePos,U_desc_positions d,neg_neg]
  simp only [pairParam,assemble,param,h,rH,zero_add,div_one,sqrt_A,combine,
    squarePhysical,momentum,amplitude,asMap,rotate_polar]
  rfl

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem square_raw (d : Symmetric F) (Q : Plane) :
    ((spaceVol.restrict (box 2)).prod haar).map
      (fun z => squarePhysical F Q z.1 z.2) =
      coverBase univ • ((squareBase.prod angle).map (pairParam Q (squareB F))) := by
  have hc := squarePhysical_cont d.smooth Q
  have hw : Measurable (fun z : State × Center =>
      squarePhysical F Q z.1 z.2) :=
    (hc.fst.fst.measurable.prodMk hc.fst.snd.measurable).prodMk hc.snd.measurable
  have hp := pairParam_meas (squareB_meas d) Q
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  let g (z : State × Center) := f (squarePhysical F Q z.1 z.2)
  let k (z : (Center × Center) × ℝ) := f (pairParam Q (squareB F) z)
  have hk : Measurable k := hf.comp hp
  rw [lintegral_map hf hw,lintegral_smul_measure,smul_eq_mul,lintegral_map hf hp]
  change (∫⁻ z, g z ∂(spaceVol.restrict (box 2)).prod haar) =
    coverBase univ * ∫⁻ z, k z ∂squareBase.prod angle
  rw [cover_swap (g := g) (hf.comp hw),lintegral_prod k hk.aemeasurable,
    ← imagePos_haar (Measurable.lintegral_prod_right' hk)]
  refine lintegral_congr fun z => ?_
  simp only [g,square_param d,k]
  exact angle_reflect (pairParam_period Q (squareB F) f (imagePos z)) (π/4)

/-- The square probability at total momentum Q is the normalized joint
Liouville shell at (Q,|Q|²/4), on physical positions and momenta. -/
theorem square_microcanonical (d : Symmetric F) (Q : Plane) :
    squareMeasure.map (squareProject d Q) =
      Dynamics.normalize (pairShell squareBase (squareB F) Q (norm2 Q/4)) := by
  have hm := squareProject_measurable d Q
  have hi := identify_meas TranslateRel
  have hp := (proj_cont 2).measurable
  have hbox : (flat 2).prod haar = ((spaceVol.restrict (box 2)).prod haar).map
      (Prod.map (proj 2) id) := by
    simpa only [Measure.map_id] using!
      Measure.map_prod_map (spaceVol.restrict (box 2)) haar hp measurable_id
  rw [squareMeasure,factorVolume,Measure.map_map hm hi,normalize_map _ (hm.comp hi),hbox,
    Measure.map_map (hm.comp hi) (hp.prodMap measurable_id),
    show (squareProject d Q ∘ identify TranslateRel) ∘ Prod.map (proj 2) id =
      (fun z => squarePhysical F Q z.1 z.2)
      from funext (fun z => squareProject_mk d Q z.1 z.2),
    square_raw d Q,normalize_smul _ coverBase_pos (measure_ne_top _ _),
    pairShell,sub_self,shell_zero _ _ (squareB_pos F),
    Measure.map_smul (hf := (assemble_meas Q).aemeasurable),normalize_coeff _ zero_lt_one,
    Measure.map_map (assemble_meas Q) (param_meas (squareB_meas d) 1 0)]
  rfl

theorem square_disintegration (d : Symmetric F)
    {g : Plane × ℝ × ((Center × Center) × Pair) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a, g (total a.2,pairEnergy (squareB F) a,a) ∂squareBase.prod volume) =
      ∫⁻ Q, ∫⁻ E, ∫⁻ a, g (Q,E,a) ∂pairShell squareBase (squareB F) Q E :=
  disintegrate_pair_joint (squareB_meas d) hg

lemma intervalShell_meas (d : Symmetric F) : MeasurableSet (intervalShell (V F)) := by
  have E : intervalShell (V F) = {x | wallProject d (wallRestore x) = x} := by
    ext x
    exact ⟨wallProject_right d x,fun h => h ▸ wallProject_mem d (wallRestore x)⟩
  rw [E]
  exact measurableSet_eq_fun ((wallProject_measurable d).comp wallRestore_meas) measurable_id

lemma squareShell_meas (d : Symmetric F) (Q : Point) :
    MeasurableSet (squareShell (U F) Q) := by
  have hp : Measurable (fun z : SquarePhase => z.2.1 + z.2.2) :=
    measurable_snd.fst.add measurable_snd.snd
  have he : Measurable (fun z : SquarePhase =>
      (norm2 z.2.1 + norm2 z.2.2) / 2 + U_desc (U F) z.1) :=
    (((norm2_cont.measurable.comp measurable_snd.fst).add
      (norm2_cont.measurable.comp measurable_snd.snd)).div_const _).add
        ((U_desc_meas (U_smooth d)).comp measurable_fst)
  exact (measurableSet_eq_fun hp measurable_const).inter
    (measurableSet_eq_fun he measurable_const)

theorem interval_iso (d : Symmetric F) :
    MeasurePreserving (intervalEquiv d) intervalMeasure (intervalLaw F) :=
  to_subtype (intervalShell_meas d) (intervalEquiv d) (interval_microcanonical d)

theorem square_iso (d : Symmetric F) (Q : Point) :
    MeasurePreserving (squareEquiv d Q) squareMeasure (squareLaw F Q) :=
  to_subtype (squareShell_meas d Q) (squareEquiv d Q) (square_microcanonical d Q)

theorem interval_probability (d : Symmetric F) : IsProbabilityMeasure (intervalLaw F) := by
  haveI := Surface.interval_probability
  rw [← (interval_iso d).map_eq]
  exact inferInstance

theorem square_probability (d : Symmetric F) (Q : Point) :
    IsProbabilityMeasure (squareLaw F Q) := by
  haveI := Surface.square_probability
  rw [← (square_iso d Q).map_eq]
  exact inferInstance

def intervalMotion (d : Symmetric F) (g : Mech F wallK I) :=
  transport (intervalEquiv d) (reflection_respects d g).flow

def squareMotion (d : Symmetric F) (g : Mech F pairK S) (Q : Momentum) :=
  transport (squareEquiv d (cartesian Q)) (translation_respects d g Q).flow

lemma intervalMotion_proj (d : Symmetric F) (g : Mech F wallK I)
    (x : IntervalSpace) (s : ℝ) :
    (intervalMotion d g s (intervalEquiv d x)).1 =
      wallProject d ((reflection_respects d g).flow s x) := by
  rw [intervalMotion,transport_link]
  rfl

lemma squareMotion_proj (d : Symmetric F) (g : Mech F pairK S)
    (Q : Momentum) (x : SquareSpace) (s : ℝ) :
    (squareMotion d g Q s (squareEquiv d (cartesian Q) x)).1 =
      squareProject d (cartesian Q) ((translation_respects d g Q).flow s x) := by
  rw [squareMotion,transport_link]
  rfl

lemma intervalMotion_lift (d : Symmetric F) (g : Mech F wallK I)
    (p : State) (s : ℝ) :
    (intervalMotion d g s (intervalEquiv d (wallClass p))).1 =
      wallPhysical F (I s p) := by
  rw [intervalMotion_proj,wallClass,Respects.flow_mk,proj_flow (deck_vector d _) g,
    wallProject_mk]

lemma squareMotion_lift (d : Symmetric F) (g : Mech F pairK S)
    (Q : Momentum) (p : State) (a : Center) (s : ℝ) :
    (squareMotion d g Q s (squareEquiv d (cartesian Q) (squareClass (p,a)))).1 =
      squarePhysical F (cartesian Q) (S s p) (drift Q s + a) := by
  rw [squareMotion_proj,squareClass,Respects.flow_mk,productAction]
  simp only [proj_flow (deck_vector d _) g,squareProject_mk]

theorem interval_action (d : Symmetric F) (g : Mech F wallK I) :
    Action (intervalMotion d g) := by
  constructor
  · intro x
    simp [intervalMotion,transport,Respects.flow_zero]
  · intro s r x
    simp [intervalMotion,transport,Respects.flow_add]

theorem square_action (d : Symmetric F) (g : Mech F pairK S) (Q : Momentum) :
    Action (squareMotion d g Q) := by
  constructor
  · intro x
    simp [squareMotion,transport,Respects.flow_zero]
  · intro s r x
    simp [squareMotion,transport,Respects.flow_add]

theorem microcanonical_invariant (d : Symmetric F) (m : ModelConclusions F Φ I S) :
    Preserves (intervalLaw F) (intervalMotion d m.interval) ∧
    ∀ Q : Momentum, Preserves (squareLaw F (cartesian Q)) (squareMotion d m.square Q) := by
  obtain ⟨_,_,hi,_⟩ := m.interval_result
  obtain ⟨_,_,hs,_⟩ := m.square_result
  exact ⟨transport_preserves (interval_iso d) hi,
    fun Q => transport_preserves (square_iso d (cartesian Q)) (hs Q)⟩

def PhysicalErgodic (d : Symmetric F) (m : ModelConclusions F Φ I S) :=
  SetErgodic (intervalLaw F) (intervalMotion d m.interval) ∧
    ∃ L : Set Line, L.Countable ∧ ∀ Q ∉ ⋃ l ∈ L, l.carrier,
      SetErgodic (squareLaw F (cartesian Q)) (squareMotion d m.square Q)

theorem microcanonical_ergodic (d : Symmetric F) (m : ModelConclusions F Φ I S)
    (h : BothErgodic I S) : PhysicalErgodic d m := by
  obtain ⟨⟨_,hi⟩,_,L,hL,hs⟩ := h
  exact ⟨transport_ergodic (interval_iso d) hi,L,hL,
    fun Q hQ => transport_ergodic (square_iso d (cartesian Q)) (hs Q hQ)⟩

end Gases.General
