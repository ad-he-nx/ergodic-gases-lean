module

public import Gases.Transfer
public import Gases.Resonance
public import Gases.Jacobi
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
/-! Composition of the ergodicity reductions for the two mechanical models.
All flow, measure and quotient hypotheses are displayed explicitly. -/
noncomputable section
namespace Gases.Dynamics
open MeasureTheory Set Filter
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {ρ : Measure Y} {Φ Ψ : ℝ → X → X} {Θ : ℝ → Y → Y}

lemma SetErgodic.functions (he : SetErgodic μ Φ) : InvariantsConstant μ Φ := by
  intro F hm _ hi
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet (f := F) ?_
  intro U hU
  apply he.2 (F ⁻¹' U) (hm hU)
  intro t
  filter_upwards [hi t] with x hx
  simp only [mem_preimage,hx]

/-- A uniform positive lower bound on clock speed prevents loss of orbit time. -/
lemma clock_onto {f : ℝ → ℝ} (hd : Differentiable ℝ f) {c : ℝ} (hc : 0 < c)
    (bound : ∀ t, c ≤ deriv f t) : Function.Surjective f := by
  intro y
  let r := |y-f 0|/c + 1
  have hr : 0 < r := by unfold r; positivity
  have lin : |y-f 0| ≤ c*r := by
    unfold r
    rw [mul_add,mul_div_cancel₀ _ hc.ne',mul_one]
    linarith
  obtain ⟨i,_,e⟩ := BG.slope (neg_lt_zero.mpr hr) (fun x _ => (hd x).hasDerivAt)
  obtain ⟨j,_,e'⟩ := BG.slope hr (fun x _ => (hd x).hasDerivAt)
  have hlo := (le_div_iff₀ (sub_pos.mpr (neg_lt_zero.mpr hr))).mp ((bound i).trans_eq e)
  have hhi := (le_div_iff₀ (sub_pos.mpr hr)).mp ((bound j).trans_eq e')
  have hy : y ∈ Icc (f (-r)) (f r) := by
    constructor <;> linarith [le_abs_self (y-f 0),neg_le_abs (y-f 0)]
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc ((neg_nonpos.mpr hr.le).trans hr.le)
    hd.continuous.continuousOn hy
  exact ⟨t,ht⟩

structure ClockChange (μ ν : Measure X) (Φ Ψ : ℝ → X → X) : Prop where
  action : ∀ t s x, Φ t (Φ s x) = Φ (t+s) x
  joint : Measurable (fun z : ℝ × X => Ψ z.1 z.2)
  invariant : Preserves ν Ψ
  density : ∃ w : X → ℝ≥0∞, Measurable w ∧ (∀ᵐ x ∂ν, w x ≠ 0) ∧ μ = ν.withDensity w
  orbit : ∀ x, ∃ τ : ℝ → ℝ, Differentiable ℝ τ ∧
    (∃ c > (0:ℝ), ∀ t, c ≤ deriv τ t) ∧ ∀ t, Ψ t x = Φ (τ t) x

theorem ClockChange.ergodic [IsFiniteMeasure ν] (h : ClockChange μ ν Φ Ψ)
    (he : SetErgodic μ Φ) : SetErgodic ν Ψ := by
  obtain ⟨w,hw,hn,eq⟩ := h.density
  have hμ : μ ≪ ν := eq.symm ▸ withDensity_absolutelyContinuous ν w
  have hν : ν ≪ μ := eq.symm ▸ withDensity_absolutelyContinuous' hw.aemeasurable hn
  apply ergodic_of_invariants h.invariant
  apply time_change he.1 h.action he.functions hμ hν h.joint
  intro x
  obtain ⟨τ,hd,⟨c,hc,hb⟩,ht⟩ := h.orbit x
  exact ⟨τ,hd,clock_onto hd hc hb,ht⟩

theorem quotient_ergodic {q : X → Y} (hq : MeasurePreserving q μ ρ)
    (hm : ∀ t, Measurable (Θ t)) (link : ∀ t, ∀ᵐ x ∂μ, q (Φ t x) = Θ t (q x))
    (he : SetErgodic μ Φ) : SetErgodic ρ Θ := by
  apply ergodic_of_invariants _ (factor hq link he.functions)
  intro t
  refine ⟨hm t,?_⟩
  calc
    ρ.map (Θ t) = (μ.map q).map (Θ t) := by rw [hq.map_eq]
    _ = μ.map (Θ t ∘ q) := Measure.map_map (hm t) hq.measurable
    _ = μ.map (q ∘ Φ t) := Measure.map_congr ((link t).mono (fun _ hx => hx.symm))
    _ = (μ.map (Φ t)).map q := (Measure.map_map hq.measurable (he.1 t).measurable).symm
    _ = ρ := by rw [(he.1 t).map_eq,hq.map_eq]

theorem reflecting_reduction [IsFiniteMeasure ν] {fold : X → Y}
    (hg : SetErgodic μ Φ) (clock : ClockChange μ ν Φ Ψ)
    (hq : MeasurePreserving fold ν ρ) (hm : ∀ t, Measurable (Θ t))
    (link : ∀ t, ∀ᵐ x ∂ν, fold (Ψ t x) = Θ t (fold x)) :
    SetErgodic ρ Θ := quotient_ergodic hq hm link (clock.ergodic hg)

theorem square_reduction [IsFiniteMeasure ν] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
    {ρ : Momentum → Measure Y} {Θ : Momentum → ℝ → Y → Y} {q : Momentum → X × Center → Y}
    (hg : SetErgodic μ Φ) (clock : ClockChange μ ν Φ Ψ)
    (hq : ∀ P, MeasurePreserving (q P) (ν.prod haar) (ρ P))
    (hm : ∀ P t, Measurable (Θ P t))
    (link : ∀ P t, ∀ᵐ x ∂ν.prod haar,
      q P (productAction Ψ P t x) = Θ P t (q P x)) :
    ∃ L : Set Line, L.Countable ∧ ∀ P ∉ ⋃ l ∈ L, l.carrier, SetErgodic (ρ P) (Θ P) := by
  have rel := clock.ergodic hg
  obtain ⟨count,good⟩ := product_outside_lines rel.1 rel.functions
  refine ⟨lines ν Ψ,count,?_⟩
  intro P hP
  obtain ⟨pr,inv⟩ := good P hP
  exact quotient_ergodic (hq P) (hm P) (link P) (ergodic_of_invariants pr inv)

end Gases.Dynamics
