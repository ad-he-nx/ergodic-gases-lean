module

public import Gases.GeneralMeasure

@[expose] public section
/-! Physical statement for arbitrary smooth conformal factors. The two
probabilities are on the physical states themselves. Almost-everywhere
claims here use those same probabilities. -/
noncomputable section
namespace Gases.General
open Set Real Surface Pole ODE Topology MeasureTheory Filter Dynamics
open scoped NNReal ContDiff ENNReal

variable {F : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {k : ℝ} {N : ℕ}
    {Φ Ψ I S : ℝ → State → State}

open Micro Mechanics
open Cap (Path)

/-- Even before any dynamical input, each resonance is a null line. -/
theorem line_null (L : Line) : volume L.carrier = 0 := by
  let B : AffineSubspace ℝ Momentum := {
    carrier := L.carrier
    smul_vsub_vadd_mem' := by
      intro c p q r hp hq hr
      simp only [Line.carrier,mem_setOf_eq,Dynamics.dot,vsub_eq_sub,vadd_eq_add,
        Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at hp hq hr ⊢
      linear_combination c*hp - c*hq + hr }
  have ht : B ≠ ⊤ := by
    obtain ⟨p,hp⟩ := L.proper
    intro eq
    apply hp
    change p ∈ B
    rw [eq]
    simp
  exact Measure.addHaar_affineSubspace volume B ht

theorem momentum_ae (d : Symmetric F) (m : ModelConclusions F Φ I S)
    (h : PhysicalErgodic d m) :
    ∀ᵐ Q : Momentum, SetErgodic (squareLaw F (cartesian Q)) (squareMotion d m.square Q) := by
  obtain ⟨L,hL,hQ⟩ := h.2
  have hn : volume (⋃ l ∈ L, l.carrier) = 0 := (measure_biUnion_null_iff hL).mpr (fun l _ => line_null l)
  exact (ae_iff.mpr (by simpa only [not_not,Set.setOf_mem_eq] using! hn) : ∀ᵐ Q : Momentum, Q ∉ ⋃ l ∈ L, l.carrier).mono hQ

/-- The state as a path in the reflecting interval. -/
def path (d : Symmetric F) (g : Mech F wallK I) (z : intervalShell (V F)) : Path where
  x s := (intervalMotion d g s z).1.1.1
  y s := (intervalMotion d g s z).1.1.2
  u s := (intervalMotion d g s z).1.2.1
  v s := (intervalMotion d g s z).1.2.2

theorem path_eq (d : Symmetric F) (g : Mech F wallK I) (z : intervalShell (V F)) :
    path d g z = wallPath d g ((intervalEquiv d).symm z) := rfl

/-- Both models, including all of their dynamical and measure-theoretic
properties. The exceptional set in total momentum is countably many
proper affine lines. The square equations use Euclidean lifts of the two
particles and the equality below identifies their projected orbits. -/
structure Conclusions (d : Symmetric F) (m : ModelConclusions F Φ I S) : Prop where
  interval : IntervalProperties (V F)
  square : SquareProperties (U F)
  interval_action : Action (intervalMotion d m.interval)
  square_action : ∀ Q, Action (squareMotion d m.square Q)
  interval_probability : IsProbabilityMeasure (intervalLaw F)
  square_probability : ∀ Q, IsProbabilityMeasure (squareLaw F Q)
  interval_invariant : Preserves (intervalLaw F) (intervalMotion d m.interval)
  square_invariant : ∀ Q, Preserves (squareLaw F (cartesian Q)) (squareMotion d m.square Q)
  ergodic : PhysicalErgodic d m
  momentum_ae : ∀ᵐ Q : Momentum,
    SetErgodic (squareLaw F (cartesian Q)) (squareMotion d m.square Q)
  reflections : ∀ z s, let q := path d m.interval z
                       reflectionLaw q.x q.u s ∧ reflectionLaw q.y q.v s
  interior : ∀ z s, let q := path d m.interval z
                    ¬atWall (q.x s) → ¬atWall (q.y s) →
                      Hamilton (fun a b => -(W a + W b + V F a b)) (1/2) q s
  regular : ∀ᵐ z ∂intervalLaw F, ∀ s, regularWallState (intervalMotion d m.interval s z).1
  finite_contacts : ∀ᵐ z ∂intervalLaw F, ∀ K : Set ℝ, IsCompact K →
    (K ∩ {s | atWall ((path d m.interval z).x s) ∨ atWall ((path d m.interval z).y s)}).Finite
  particles : ∀ Q z, ∃ p q : Path, ∀ s,
    PairMotion (U F) (cartesian Q) p q s ∧
    particleView p q s = (squareMotion d m.square Q s z).1
  interval_disintegration : ∀ {g : ℝ × (Plane × Plane) → ℝ≥0∞}, Measurable g →
    (∫⁻ a, g (energy (1/2) (intervalB F) a,a) ∂intervalBase.prod volume) =
      ∫⁻ E, ∫⁻ a, g (E,a) ∂shell intervalBase (1/2) (intervalB F) E
  square_disintegration : ∀ {g : Plane × ℝ × ((Center × Center) × Pair) → ℝ≥0∞}, Measurable g →
    (∫⁻ a, g (total a.2,pairEnergy (squareB F) a,a) ∂squareBase.prod volume) =
      ∫⁻ Q, ∫⁻ E, ∫⁻ a, g (Q,E,a) ∂pairShell squareBase (squareB F) Q E

def Gas (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ (Φ I S : ℝ → State → State) (d : Symmetric F) (m : ModelConclusions F Φ I S),
    Conclusions d m

theorem transfer (d : Symmetric F) (hV : IntervalProperties (V F))
    (hU : SquareProperties (U F)) (g : TangentFlow (vector F unitRate) Φ)
    (E : SetErgodic (geoVolume F pairK 2) (descend 2 Φ)) : Gas F := by
  obtain ⟨I,S,m⟩ := models d g
  have h := microcanonical_ergodic d m (ergodic_both d m E)
  obtain ⟨hi,hs⟩ := microcanonical_invariant d m
  have r := (MeasurePreserving.symm (intervalEquiv d) (interval_iso d)).quasiMeasurePreserving
  exact ⟨Φ,I,S,d,m,hV,hU,interval_action d m.interval,square_action d m.square,
    interval_probability d,square_probability d,hi,hs,h,momentum_ae d m h,
    fun z s => physical_reflections d m.interval ((intervalEquiv d).symm z) s,
    fun z s => physical_interior d m.interval ((intervalEquiv d).symm z) s,
    r.tendsto_ae.eventually (regular_wall_ae d m.interval),
    r.tendsto_ae.eventually (physical_finite_contacts d m.interval),
    fun Q z => physical_particles d m.square Q ((squareEquiv d (cartesian Q)).symm z),
    interval_disintegration d,square_disintegration d⟩

theorem transfer_of_complete (d : Symmetric F) (hV : IntervalProperties (V F))
    (hU : SquareProperties (U F)) (g : Geo F Φ)
    (E : SetErgodic (geoVolume F pairK 2) (descend 2 Φ)) : Gas F :=
  transfer d hV hU (tangent_flow (deck_vector d unitRate) (vector_smooth d.smooth unit_smooth) g) E

end Gases.General
