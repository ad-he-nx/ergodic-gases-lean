module

public import Gases.BurnsGerber
public import Gases.FiberTrajectories
public import Gases.FiberParticles

@[expose] public section
/-! The smooth assertion of Theorem 1 on the two physical energy shells. -/
noncomputable section
namespace Gases
open Set Filter Topology MeasureTheory Surface Dynamics Mechanics

def SmoothGas (t e : ℝ) :=
  ∃ (P : ℝ → ℝ → ℝ) (Φ I S : ℝ → State → State)
    (d : Data P t e) (m : ModelConclusions P t e Φ I S),
    MetricProperties P t e ∧ IntervalProperties (V P t e) ∧ SquareProperties (U P t e) ∧
    Micro.PhysicalErgodic d m ∧
    (∀ x s, let q := wallPath d m.interval x
            reflectionLaw q.x q.u s ∧ reflectionLaw q.y q.v s) ∧
    (∀ x s, let q := wallPath d m.interval x
            ¬atWall (q.x s) → ¬atWall (q.y s) →
              Hamilton (fun a b => -(W a + W b + V P t e a b)) (1/2) q s) ∧
    (∀ᵐ x ∂intervalMeasure, ∀ K : Set ℝ, IsCompact K →
      (K ∩ {s | atWall ((wallPath d m.interval x).x s) ∨
        atWall ((wallPath d m.interval x).y s)}).Finite) ∧
    ∀ (Q : Momentum) (x : SquareSpace), ∃ p q : Cap.Path, ∀ s,
      PairMotion (U P t e) (Q 0,Q 1) p q s ∧
      particleView p q s = squareProject d (Q 0,Q 1) ((translation_respects d m.square Q).flow s x)

theorem theorem_one_smooth {t : ℝ} (ht : Param t) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), SmoothGas t e := by
  filter_upwards [smooth_construction ht] with e h
  obtain ⟨P,d,M,I,S⟩ := h
  obtain ⟨Φ,i,s,m⟩ := models d
  exact ⟨P,Φ,i,s,d,m,M,I,S,physical_ergodic d m,physical_reflections d m.interval,
    physical_interior d m.interval,physical_finite_contacts d m.interval,physical_particles d m.square⟩

end Gases
