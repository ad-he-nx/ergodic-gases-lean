module

public import Gases.Reflections
public import Gases.Translations

@[expose] public section
/-! The two quotient flows. On the unfolded interval k² = 1/2. For the
square the similarity (z,w) ↦ (z+w,z-w) makes the coefficient k² = 2
in the lifted Hamiltonian, or 1 in the relative Hamiltonian. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Dynamics
open scoped ENNReal
open Cap (Path)

abbrev wallK : ℝ := √(1/2)
abbrev pairK : ℝ := √2

lemma wall_pos : 0 < wallK := by unfold wallK; positivity
lemma pair_pos : 0 < pairK := by unfold pairK; positivity

instance first_side : Fact (0 < side 1) := ⟨by simp [side]; positivity⟩
instance second_side : Fact (0 < side 2) := ⟨by simp [side]; positivity⟩

lemma flat_pos (N : ℕ) [h : Fact (0 < side N)] : flat N univ ≠ 0 := by
  rw [flat,Measure.map_apply (proj_cont N).measurable MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,box_mass]
  have := h.out
  positivity

theorem interval_probability : IsProbabilityMeasure intervalMeasure :=
  factor_prob _ (flat_pos 1)

theorem square_probability : IsProbabilityMeasure squareMeasure := by
  apply factor_prob
  rw [← univ_prod_univ,Measure.prod_prod]
  simp [flat_pos 2]

abbrev Geo (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) :=
  CompleteFlow (vector F unitRate) Φ
abbrev Mech (F : ℝ → ℝ → ℝ) (k : ℝ) (Ψ : ℝ → State → State) :=
  CompleteFlow (vector F (physicalRate k)) Ψ

variable {P F : ℝ → ℝ → ℝ} {e t : ℝ} {Φ I S : ℝ → State → State}

def unfoldInterval (F : ℝ → ℝ → ℝ) (I : ℝ → State → State) (p : State) :=
  mechanical wallK F (fun s => I s p)

def relativeSquare (F : ℝ → ℝ → ℝ) (S : ℝ → State → State) (p : State) :=
  relative (mechanical pairK F (fun s => S s p))

theorem unfolded_hamilton (d : Data P t e) (g : Mech (metricLog P t e) wallK I)
    (p : State) (s : ℝ) :
    Hamilton (fun x y => -(W x + W y + V P t e x y)) (1/2)
      (unfoldInterval (metricLog P t e) I p) s := by
  have H := hamiltonian_lift d wall_pos.ne' (g.motion p s)
  have he : (fun x y => -(W x + W y + V P t e x y)) = A P t e := by
    funext x y
    rw [total_potential,neg_neg]
  rw [he]
  simpa only [wallK,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)] using! H

theorem square_hamilton (d : Data P t e) (g : Mech (metricLog P t e) pairK S)
    (p : State) (s : ℝ) :
    Hamilton (fun z w => -U P t e z w) 1 (relativeSquare (metricLog P t e) S p) s := by
  apply relative_hamiltonian d
  simpa only [pairK,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] using!
    hamiltonian_lift d pair_pos.ne' (g.motion p s)

/-- The conclusions reached for the actual quotient dynamics, with the
two remaining geodesic ergodicity implications displayed explicitly. -/
structure ModelConclusions (P : ℝ → ℝ → ℝ) (t e : ℝ)
    (Φ I S : ℝ → State → State) : Prop where
  geodesic : GeometricConclusions (metricLog P t e) Φ
  interval : Mech (metricLog P t e) wallK I
  square : Mech (metricLog P t e) pairK S
  wall_equations : ∀ p s, Hamilton (fun x y => -(W x + W y + V P t e x y)) (1/2)
      (unfoldInterval (metricLog P t e) I p) s
  pair_equations : ∀ p s, Hamilton (fun z w => -U P t e z w) 1
      (relativeSquare (metricLog P t e) S p) s
  interval_result : ∃ h : Respects ReflectRel (descend 1 I),
    IsProbabilityMeasure intervalMeasure ∧ Preserves intervalMeasure h.flow ∧
    (SetErgodic (geoVolume (metricLog P t e) wallK 1) (descend 1 Φ) →
      SetErgodic intervalMeasure h.flow)
  square_result : ∃ h : ∀ Q : Momentum, Respects TranslateRel (productAction (descend 2 S) Q),
    IsProbabilityMeasure squareMeasure ∧ (∀ Q, Preserves squareMeasure (h Q).flow) ∧
    (SetErgodic (geoVolume (metricLog P t e) pairK 2) (descend 2 Φ) →
      ∃ L : Set Line, L.Countable ∧ ∀ Q ∉ ⋃ l ∈ L, l.carrier,
        SetErgodic squareMeasure (h Q).flow)

theorem models (d : Data P t e) : ∃ Φ I S, ModelConclusions P t e Φ I S := by
  obtain ⟨Φ,g⟩ := lifted_flow d unit_smooth
  obtain ⟨I,i⟩ := lifted_flow d (physical_smooth wallK)
  obtain ⟨S,j⟩ := lifted_flow d (physical_smooth pairK)
  have geom := geometry d g
  have r := reflection_respects d i
  have u := translation_respects d j
  have mi : Preserves (flat 1) (descend 1 I) := physical_preserves d wall_pos geom.flow i
  have ms : Preserves (flat 2) (descend 2 S) := physical_preserves d pair_pos geom.flow j
  refine ⟨Φ,I,S,geom,i,j,unfolded_hamilton d i,square_hamilton d j,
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

end Gases.Surface
