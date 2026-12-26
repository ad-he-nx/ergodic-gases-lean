module

public import Gases.Models

public import PairSums.MassWeighted
public import PairSums.MassRidges

@[expose] public section
/-! A chart centered at any proposed cap center turns the Jacobi
factor of a physical sum of pair potentials into pairFactor. -/
noncomputable section
namespace PairSums
open Real
open scoped ContDiff

def offsets (q : Triple) : Triple :=
  (q.2.1-q.2.2,q.2.2-q.1,q.1-q.2.1)

theorem pairJacobi_chart (B : Plane →ₗ[ℝ] Triple) (q : Triple) (E : ℝ)
    (V₁ V₂ V₃ : ℝ → ℝ) :
    (fun X => pairJacobi E V₁ V₂ V₃ (q + B X)) =
      pairFactor B (offsets q) E (-V₁) (-V₂) (-V₃) := by
  funext X
  simp only [pairJacobi,pairFactor,offsets,Prod.fst_add,Prod.snd_add,Pi.neg_apply]
  simp only [show ∀ x y a b : ℝ, x+a-(y+b)=x-y+a-b by intros;ring]
  ring

open scoped ENat

variable {m₁ m₂ m₃ : ℝ} {B : Plane →ₗ[ℝ] Triple} {n : WithTop ℕ∞}

theorem pairJacobi_weighted_ridges_full
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hB : WeightedFrame m₁ m₂ m₃ B)
    (q : Triple) (E : ℝ) {V₁ V₂ V₃ : ℝ → ℝ}
    (hv₁ : ContDiff ℝ n V₁) (hv₂ : ContDiff ℝ n V₂) (hv₃ : ContDiff ℝ n V₃) :
    ∃ (u v w : Plane) (f g h : ℝ → ℝ), u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      u + v + w = 0 ∧ dot u v = -(1/m₃) ∧ dot v w = -(1/m₁) ∧ dot w u = -(1/m₂) ∧
      ContDiff ℝ n f ∧ ContDiff ℝ n g ∧ ContDiff ℝ n h ∧
      (fun X => pairJacobi E V₁ V₂ V₃ (q + unweight m₁ m₂ m₃ (B X))) =
        (fun X => ridge u f X + ridge v g X + ridge w h X) := by
  have he := pairFactor_ridges_full h₁ h₂ h₃ (hB.physical h₁ h₂ h₃)
    (offsets q) E (show ContDiff ℝ n (-V₁) from hv₁.neg) (show ContDiff ℝ n (-V₂) from hv₂.neg)
    (show ContDiff ℝ n (-V₃) from hv₃.neg)
  rw [←pairJacobi_chart] at he
  exact he

end PairSums
