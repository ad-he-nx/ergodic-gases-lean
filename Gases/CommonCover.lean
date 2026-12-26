module

public import Gases.LocalErgodic
public import Gases.QuotientFlows

@[expose] public section
/-! Full support and comparison of invariant null sets on different
covers. A single Hopf argument on the 4π cover suffices for both gases. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter Dynamics
open scoped ENNReal Pointwise

variable {N : ℕ} {Φ I S : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t k : ℝ}

local instance coverCirc : Fact (0 < 2*π) := ⟨by positivity⟩

theorem flat_null_iff [Fact (0 < side N)] {A : Set (Bundle N)} (hA : MeasurableSet A) :
    flat N A = 0 ↔ spaceVol (proj N ⁻¹' A) = 0 := by
  rw [flat,Measure.map_apply (proj_cont N).measurable hA,
    Measure.restrict_apply ((proj_cont N).measurable hA)]
  haveI : VAddInvariantMeasure (lattice N) State spaceVol :=
    ⟨fun l B _ => measure_preimage_add spaceVol (l:State) B⟩
  refine ⟨(fundamental (box_meas N) (box_reps N)).measure_zero_of_invariant _ ?_,
    fun h => measure_mono_null inter_subset_left h⟩
  intro l
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  change proj N (((-l : lattice N) : State) + x) ∈ A ↔ proj N x ∈ A
  rw [proj_add,show proj N ((-l : lattice N) : State) = 0 from (-l).property,zero_add]

instance flat_full [Fact (0 < side N)] : (flat N).IsOpenPosMeasure := by
  constructor
  intro U o ne
  exact mt (flat_null_iff o.measurableSet).mp
    ((o.preimage (proj_cont N)).measure_pos spaceVol (ne.preimage (proj_onto N))).ne'

lemma flat_ac (d : Data P t e) (hk : 0 < k) :
    flat N ≪ geoVolume (metricLog P t e) k N :=
  withDensity_absolutelyContinuous' (density_cont d k N).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (density_pos _ hk x)).ne')

theorem geo_ae_iff [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    {A : Bundle N → Prop} (h : MeasurableSet {x | A x}) :
    (∀ᵐ x ∂geoVolume (metricLog P t e) k N, A x) ↔ ∀ᵐ p ∂spaceVol, A (proj N p) := by
  rw [ae_iff,ae_iff]
  exact ⟨fun hp => (flat_null_iff h.compl).mp (flat_ac d hk hp),
    fun hp => withDensity_absolutelyContinuous _ _ ((flat_null_iff h.compl).mpr hp)⟩

theorem accessible_ergodic [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : GeometricConclusions (metricLog P t e) Φ)
    (b : Hopf.Accessible (geoVolume (metricLog P t e) k N)
      (descend N Φ) (exterior (metricLog P t e) N)) :
    SetErgodic (geoVolume (metricLog P t e) k N) (descend N Φ) := by
  haveI : IsFiniteMeasure (geoVolume (metricLog P t e) k N) :=
    weighted_finite (density_cont d k N) (density_pos _ hk)
  haveI : (geoVolume (metricLog P t e) k N).IsOpenPosMeasure :=
    (flat_ac d hk).isOpenPosMeasure
  exact Hopf.hopf_ergodic (g.action N) (g.preserves N k hk) (g.open_set N)
    (g.connected N).isConnected.isPreconnected (g.saturation N k) b

def reduceCover (N : ℕ) (x : Bundle N) := proj 1 (representative N x)

lemma reduce_proj (N : ℕ) (p : State) : reduceCover N (proj N p) = proj 1 p := by
  have h : Deck (proj 1) := by
    have e : ((2*π : ℝ) : AddCircle (side 1)) = 0 := by
      convert! AddCircle.coe_period (side 1) using 2
      simp [side]
    have a : proj 1 (px,0) = 0 := Prod.ext (Prod.ext e (AddCircle.coe_zero _)) (AddCircle.coe_zero _)
    have b : proj 1 (py,0) = 0 := Prod.ext (Prod.ext (AddCircle.coe_zero _) e) (AddCircle.coe_zero _)
    have c : proj 1 (0,2*π) = 0 :=
      Prod.ext (Prod.ext (AddCircle.coe_zero _) (AddCircle.coe_zero _)) (AddCircle.coe_period _)
    constructor
    · intro x; rw [proj_add,a,add_zero]
    · intro x; rw [proj_add,b,add_zero]
    · intro x; rw [proj_add,c,add_zero]
  exact h.compatible (proj_rep (proj N p))

lemma reduce_cont (N : ℕ) : Continuous (reduceCover N) := by
  rw [(proj_quot N).continuous_iff]
  simpa only [Function.comp_def,reduce_proj] using! (show Continuous (proj 1) from proj_cont 1)


theorem smaller_ergodic [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : GeometricConclusions (metricLog P t e) Φ)
    (E : SetErgodic (geoVolume (metricLog P t e) k N) (descend N Φ)) :
    SetErgodic (geoVolume (metricLog P t e) wallK 1) (descend 1 Φ) := by
  refine ⟨g.preserves 1 _ wall_pos,?_⟩
  intro A hA hI
  haveI : IsFiniteMeasure (geoVolume (metricLog P t e) wallK 1) :=
    weighted_finite (density_cont d wallK 1) (density_pos _ wall_pos)
  let B := Hopf.core (descend 1 Φ) A
  have hB : MeasurableSet B := Hopf.core_meas (g.action 1) hA
  have eq := Hopf.core_ae (g.action 1) hA hI
  have hC := (reduce_cont N).measurable hB
  have hi : ∀ s, ∀ᵐ x ∂geoVolume (metricLog P t e) k N,
      descend N Φ s x ∈ reduceCover N ⁻¹' B ↔ x ∈ reduceCover N ⁻¹' B := by
    intro s
    apply Eventually.of_forall
    intro x
    obtain ⟨p,rfl⟩ := proj_onto N x
    rw [mem_preimage,mem_preimage,proj_flow g.periods g.flow.toCompleteFlow,
      reduce_proj,reduce_proj,← proj_flow g.periods g.flow.toCompleteFlow]
    exact Hopf.core_invariant (g.action 1) A s _
  rcases E.2 _ hC hi with yes|no
  · left
    have H := (geo_ae_iff d hk (A := fun x => x ∈ reduceCover N ⁻¹' B) hC).mp yes
    simp only [mem_preimage,reduce_proj] at H
    filter_upwards [(geo_ae_iff d wall_pos (A := fun x => x ∈ B) hB).mpr H,eq]
      with x hx q using q.mp hx
  · right
    have H := (geo_ae_iff d hk (A := fun x => x ∉ reduceCover N ⁻¹' B) hC.compl).mp no
    simp only [mem_preimage,reduce_proj] at H
    filter_upwards [(geo_ae_iff d wall_pos (A := fun x => x ∉ B) hB.compl).mpr H,eq]
      with x hx q using fun hf => hx (q.mpr hf)

def BothErgodic (I S : ℝ → State → State) :=
  (∃ h : Respects ReflectRel (descend 1 I), SetErgodic intervalMeasure h.flow) ∧
  ∃ (h : ∀ Q : Momentum, Respects TranslateRel (productAction (descend 2 S) Q))
    (L : Set Line), L.Countable ∧ ∀ Q ∉ ⋃ l ∈ L, l.carrier,
      SetErgodic squareMeasure (h Q).flow

theorem accessible_both (d : Data P t e) (m : ModelConclusions P t e Φ I S)
    (b : Hopf.Accessible (geoVolume (metricLog P t e) pairK 2)
      (descend 2 Φ) (exterior (metricLog P t e) 2)) : BothErgodic I S := by
  have E := accessible_ergodic d pair_pos m.geodesic b
  obtain ⟨r,_,_,hr⟩ := m.interval_result
  obtain ⟨u,_,_,hu⟩ := m.square_result
  exact ⟨⟨r,hr (smaller_ergodic d pair_pos m.geodesic E)⟩,⟨u,hu E⟩⟩

end Gases.Surface
