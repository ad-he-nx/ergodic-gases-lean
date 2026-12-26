module

public import Gases.Models

public import Gases.TorusCone

@[expose] public section
/-! Flows and probability measures on the quotients by the specified
geometric identifications. -/
noncomputable section
namespace Gases.Dynamics
open MeasureTheory Set Filter Relation
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {Φ : ℝ → X → X}

lemma normalized [IsFiniteMeasure μ] (hμ : μ univ ≠ 0) : IsProbabilityMeasure (normalize μ) := by
  rw [isProbabilityMeasure_iff,normalize,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel hμ (measure_ne_top _ _)

lemma normalized_ergodic [IsFiniteMeasure μ] (h : SetErgodic μ Φ) : SetErgodic (normalize μ) Φ := by
  have ae : ae (normalize μ) = ae μ := by
    ext s
    rw [mem_ae_iff,mem_ae_iff,normalize,Measure.smul_apply,smul_eq_mul,mul_eq_zero,
      ENNReal.inv_eq_zero]
    simp
  refine ⟨fun t => (h.1 t).smul_measure _,?_⟩
  intro s hs hi
  rw [ae] at hi ⊢
  exact h.2 _ hs hi

abbrev Factor (r : X → X → Prop) := Quotient (EqvGen.setoid r)
def identify (r : X → X → Prop) (x : X) : Factor r := Quotient.mk _ x
lemma identify_meas (r : X → X → Prop) : Measurable (identify r) :=
  @measurable_quotient_mk' X _ (EqvGen.setoid r)

def factorVolume (r : X → X → Prop) (μ : Measure X) := (normalize μ).map (identify r)

lemma factor_prob (r : X → X → Prop) [IsFiniteMeasure μ] (hμ : μ univ ≠ 0) :
    IsProbabilityMeasure (factorVolume r μ) := by
  haveI := normalized hμ
  unfold factorVolume; infer_instance

structure Respects (r : X → X → Prop) (Φ : ℝ → X → X) : Prop where
  start : ∀ x, Φ 0 x = x
  action : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x
  meas : ∀ t, Measurable (Φ t)
  same : ∀ t x y, r x y → r (Φ t x) (Φ t y)

namespace Respects
variable {r : X → X → Prop} (d : Respects r Φ)
include d
lemma compatible (s : ℝ) {x y : X} (h : EqvGen r x y) : EqvGen r (Φ s x) (Φ s y) := by
  induction h with
  | rel x y h => exact EqvGen.rel _ _ (d.same s x y h)
  | refl => exact EqvGen.refl _
  | symm _ _ _ a => exact EqvGen.symm _ _ a
  | trans _ _ _ _ _ a b => exact EqvGen.trans _ _ _ a b

def flow (s : ℝ) : Factor r → Factor r := Quotient.map (Φ s) (fun _ _ h => d.compatible s h)
@[simp] lemma flow_mk (s : ℝ) (x : X) : d.flow s (identify r x) = identify r (Φ s x) := rfl
lemma flow_meas (s : ℝ) : Measurable (d.flow s) :=
  fun _ hs => ((identify_meas r).comp (d.meas s)) hs

lemma flow_zero (x : Factor r) : d.flow 0 x = x := by
  refine Quotient.inductionOn x (fun y => ?_)
  exact congrArg (identify r) (d.start y)
lemma flow_add (s t : ℝ) (x : Factor r) : d.flow s (d.flow t x) = d.flow (s+t) x := by
  refine Quotient.inductionOn x (fun y => ?_)
  exact congrArg (identify r) (d.action s t y)

lemma invariant (hp : Preserves μ Φ) : Preserves (factorVolume r μ) d.flow := by
  intro t
  refine ⟨d.flow_meas t,?_⟩
  rw [factorVolume,Measure.map_map (d.flow_meas t) (identify_meas r)]
  change (normalize μ).map (identify r ∘ Φ t) = _
  rw [← Measure.map_map (identify_meas r) (d.meas t),normalize,((hp t).smul_measure _).map_eq]

theorem ergodic [IsFiniteMeasure μ] (h : SetErgodic μ Φ) :
    SetErgodic (factorVolume r μ) d.flow :=
  quotient_ergodic (q := identify r) ⟨identify_meas r,rfl⟩ d.flow_meas
    (fun _ => Eventually.of_forall fun _ => rfl) (normalized_ergodic h)
end Respects
end Gases.Dynamics
