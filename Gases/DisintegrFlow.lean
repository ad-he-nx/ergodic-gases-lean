module

public import Gases.Models

public import Gases.DisintegrSquare
public import Gases.FiberInterval
public import Gases.FiberSquare
public import Gases.CommonCover

@[expose] public section
/-! Transport to the physical energy surfaces as measurable spaces. Their
probabilities are obtained by restricting the explicit disintegrations to
these subtypes. The trajectories use actual positions and momenta. -/
noncomputable section
namespace Gases.Micro
open MeasureTheory Real Set Function Dynamics Surface Mechanics Pole ODE Filter
open scoped ENNReal

section Transport
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {Φ : ℝ → X → X}

def transport (e : X ≃ᵐ Y) (Φ : ℝ → X → X) (s : ℝ) (y : Y) := e (Φ s (e.symm y))

lemma transport_meas (e : X ≃ᵐ Y) (h : Preserves μ Φ) (s : ℝ) :
    Measurable (transport e Φ s) :=
  e.measurable.comp ((h s).measurable.comp e.symm.measurable)

lemma transport_link (e : X ≃ᵐ Y) (Φ : ℝ → X → X) (s : ℝ) (x : X) :
    transport e Φ s (e x) = e (Φ s x) := by simp [transport]

theorem transport_preserves {e : X ≃ᵐ Y} (he : MeasurePreserving e μ ν) (h : Preserves μ Φ) :
    Preserves ν (transport e Φ) := by
  intro s
  refine ⟨transport_meas e h s,?_⟩
  have E : transport e Φ s ∘ e = e ∘ Φ s := funext (transport_link e Φ s)
  rw [← he.map_eq,Measure.map_map (transport_meas e h s) e.measurable,E,
    ← Measure.map_map e.measurable (h s).measurable,(h s).map_eq]

theorem transport_ergodic {e : X ≃ᵐ Y} (he : MeasurePreserving e μ ν) (h : SetErgodic μ Φ) :
    SetErgodic ν (transport e Φ) :=
  quotient_ergodic he (transport_meas e h.1)
    (fun s => Eventually.of_forall (fun x => (transport_link e Φ s x).symm)) h

lemma to_subtype {S : Set Y} (hs : MeasurableSet S) (e : X ≃ᵐ S)
    (he : μ.map (fun x => (e x).1) = ν) :
    MeasurePreserving e μ (ν.comap ((↑) : S → Y)) := by
  refine ⟨e.measurable,?_⟩
  rw [← he,show (fun x => (e x).1) = ((↑) : S → Y) ∘ e from rfl,
    ← Measure.map_map measurable_subtype_coe e.measurable,
    (MeasurableEmbedding.subtype_coe hs).comap_map]

end Transport

variable {P : ℝ → ℝ → ℝ} {e t : ℝ}
    {Φ I S : ℝ → State → State}

lemma intervalShell_meas (d : Data P t e) : MeasurableSet (intervalShell (V P t e)) := by
  have E : intervalShell (V P t e) = {x | wallProject d (wallRestore x) = x} := by
    ext x
    exact ⟨wallProject_right d x,fun h => h ▸ wallProject_mem d (wallRestore x)⟩
  rw [E]
  exact measurableSet_eq_fun ((wallProject_measurable d).comp wallRestore_meas) measurable_id

lemma squareShell_meas (d : Data P t e) (Q : Point) :
    MeasurableSet (squareShell (U P t e) Q) := by
  have hp : Measurable (fun z : SquarePhase => z.2.1 + z.2.2) :=
    measurable_snd.fst.add measurable_snd.snd
  have he : Measurable (fun z : SquarePhase =>
      (norm2 z.2.1 + norm2 z.2.2) / 2 + U_desc (U P t e) z.1) :=
    (((norm2_cont.measurable.comp measurable_snd.fst).add
      (norm2_cont.measurable.comp measurable_snd.snd)).div_const _).add
        ((U_desc_meas (U_smooth d)).comp measurable_fst)
  exact (measurableSet_eq_fun hp measurable_const).inter
    (measurableSet_eq_fun he measurable_const)

def intervalLaw (P : ℝ → ℝ → ℝ) (t e : ℝ) : Measure (intervalShell (V P t e)) :=
  (Dynamics.normalize (shell intervalBase (1/2) (intervalB P t e) 0)).comap Subtype.val

def squareLaw (P : ℝ → ℝ → ℝ) (t e : ℝ) (Q : Point) : Measure (squareShell (U P t e) Q) :=
  (Dynamics.normalize (pairShell squareBase (squareB P t e) Q (norm2 Q/4))).comap Subtype.val

theorem interval_iso (d : Data P t e) :
    MeasurePreserving (intervalEquiv d) intervalMeasure (intervalLaw P t e) :=
  to_subtype (intervalShell_meas d) (intervalEquiv d) (interval_microcanonical d)

theorem square_iso (d : Data P t e) (Q : Point) :
    MeasurePreserving (squareEquiv d Q) squareMeasure (squareLaw P t e Q) :=
  to_subtype (squareShell_meas d Q) (squareEquiv d Q) (square_microcanonical d Q)

theorem interval_probability (d : Data P t e) : IsProbabilityMeasure (intervalLaw P t e) := by
  haveI := Surface.interval_probability
  rw [← (interval_iso d).map_eq]
  exact inferInstance

theorem square_probability (d : Data P t e) (Q : Point) :
    IsProbabilityMeasure (squareLaw P t e Q) := by
  haveI := Surface.square_probability
  rw [← (square_iso d Q).map_eq]
  exact inferInstance

def intervalMotion (d : Data P t e) (g : Mech (metricLog P t e) wallK I) :=
  transport (intervalEquiv d) (reflection_respects d g).flow

def squareMotion (d : Data P t e) (g : Mech (metricLog P t e) pairK S) (Q : Momentum) :=
  transport (squareEquiv d (cartesian Q)) (translation_respects d g Q).flow

lemma intervalMotion_proj (d : Data P t e) (g : Mech (metricLog P t e) wallK I)
    (x : IntervalSpace) (s : ℝ) :
    (intervalMotion d g s (intervalEquiv d x)).1 =
      wallProject d ((reflection_respects d g).flow s x) := by
  rw [intervalMotion,transport_link]
  rfl

lemma squareMotion_proj (d : Data P t e) (g : Mech (metricLog P t e) pairK S)
    (Q : Momentum) (x : SquareSpace) (s : ℝ) :
    (squareMotion d g Q s (squareEquiv d (cartesian Q) x)).1 =
      squareProject d (cartesian Q) ((translation_respects d g Q).flow s x) := by
  rw [squareMotion,transport_link]
  rfl

lemma intervalMotion_lift (d : Data P t e) (g : Mech (metricLog P t e) wallK I)
    (p : State) (s : ℝ) :
    (intervalMotion d g s (intervalEquiv d (wallClass p))).1 =
      wallPhysical (metricLog P t e) (I s p) := by
  rw [intervalMotion_proj,wallClass,Respects.flow_mk,proj_flow (deck_vector d _) g,
    wallProject_mk]

lemma squareMotion_lift (d : Data P t e) (g : Mech (metricLog P t e) pairK S)
    (Q : Momentum) (p : State) (a : Center) (s : ℝ) :
    (squareMotion d g Q s (squareEquiv d (cartesian Q) (squareClass (p,a)))).1 =
      squarePhysical (metricLog P t e) (cartesian Q) (S s p) (drift Q s + a) := by
  rw [squareMotion_proj,squareClass,Respects.flow_mk,productAction]
  simp only [proj_flow (deck_vector d _) g,squareProject_mk]

theorem interval_action (d : Data P t e) (g : Mech (metricLog P t e) wallK I) :
    Action (intervalMotion d g) := by
  constructor
  · intro x
    simp [intervalMotion,transport,Respects.flow_zero]
  · intro s r x
    simp [intervalMotion,transport,Respects.flow_add]

theorem square_action (d : Data P t e) (g : Mech (metricLog P t e) pairK S) (Q : Momentum) :
    Action (squareMotion d g Q) := by
  constructor
  · intro x
    simp [squareMotion,transport,Respects.flow_zero]
  · intro s r x
    simp [squareMotion,transport,Respects.flow_add]

theorem microcanonical_invariant (d : Data P t e) (m : ModelConclusions P t e Φ I S) :
    Preserves (intervalLaw P t e) (intervalMotion d m.interval) ∧
    ∀ Q : Momentum, Preserves (squareLaw P t e (cartesian Q)) (squareMotion d m.square Q) := by
  obtain ⟨_,_,hi,_⟩ := m.interval_result
  obtain ⟨_,_,hs,_⟩ := m.square_result
  exact ⟨transport_preserves (interval_iso d) hi,
    fun Q => transport_preserves (square_iso d (cartesian Q)) (hs Q)⟩

def PhysicalErgodic (d : Data P t e) (m : ModelConclusions P t e Φ I S) :=
  SetErgodic (intervalLaw P t e) (intervalMotion d m.interval) ∧
    ∃ L : Set Line, L.Countable ∧ ∀ Q ∉ ⋃ l ∈ L, l.carrier,
      SetErgodic (squareLaw P t e (cartesian Q)) (squareMotion d m.square Q)

theorem microcanonical_ergodic (d : Data P t e) (m : ModelConclusions P t e Φ I S)
    (h : BothErgodic I S) : PhysicalErgodic d m := by
  obtain ⟨⟨_,hi⟩,_,L,hL,hs⟩ := h
  exact ⟨transport_ergodic (interval_iso d) hi,L,hL,
    fun Q hQ => transport_ergodic (square_iso d (cartesian Q)) (hs Q hQ)⟩

theorem accessible_physical (d : Data P t e) (m : ModelConclusions P t e Φ I S)
    (b : Hopf.Accessible (geoVolume (metricLog P t e) pairK 2)
      (descend 2 Φ) (exterior (metricLog P t e) 2)) : PhysicalErgodic d m :=
  microcanonical_ergodic d m (accessible_both d m b)

end Gases.Micro
