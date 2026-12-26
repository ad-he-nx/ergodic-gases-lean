module

public import Gases.Models

public import PairSums.JetConversion
public import PairSums.MassObstruction
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PairSums
open Real Set
open scoped ContDiff
set_option maxHeartbeats 600000
variable {a C : ℝ} {u v w : Plane}

variable {m₁ m₂ m₃ : ℝ} {B : Plane →ₗ[ℝ] Triple}

/- Matching of the whole differential at each order on the circle. -/

theorem differential_obstruction (ha : 0 < a) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hB : Frame m₁ m₂ m₃ B) (c : Triple) (E : ℝ) {g₁ g₂ g₃ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂) (hg₃ : ContDiff ℝ ∞ g₃) :
    ¬ Same 3 (pairFactor B c E g₁ g₂ g₃) C a ∧
    (Same 2 (pairFactor B c E g₁ g₂ g₃) C a → m₁ = m₂ ∧ m₂ = m₃) := by
  obtain ⟨neg,eq⟩ := obstruction (C := C) ha h₁ h₂ h₃ hB c E hg₁ hg₂ hg₃
  have sm : ContDiff ℝ ∞ (pairFactor B c E g₁ g₂ g₃) := by
    obtain ⟨u,v,w,f,g,h,_,_,_,hf,hg,hh,he⟩ := pairFactor_ridges h₁ h₂ h₃ hB c E hg₁ hg₂ hg₃
    rw [he]
    exact ridge_sum_smooth hf hg hh u v w
  constructor
  · intro H
    apply neg
    intro p hp u v w
    rw [jet_eq sm,jet_eq (cap_smooth ha C),H p hp]
  · intro H
    apply eq
    intro p hp v w
    rw [second_eq sm,second_eq (cap_smooth ha C),H p hp]

/-- Three particles with arbitrary smooth pair laws and an arbitrary
center in a mass-isometric relative chart. Periodicity is unnecessary. -/
theorem local_obstruction (ha : 0 < a) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hB : Frame m₁ m₂ m₃ B) (q : Triple) (E C : ℝ) {V₁ V₂ V₃ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ ∞ V₁) (hV₂ : ContDiff ℝ ∞ V₂) (hV₃ : ContDiff ℝ ∞ V₃) :
    ¬ Same 3 (fun X => pairJacobi E V₁ V₂ V₃ (q+B X)) C a ∧
    (Same 2 (fun X => pairJacobi E V₁ V₂ V₃ (q+B X)) C a → m₁ = m₂ ∧ m₂ = m₃) := by
  rw [pairJacobi_chart]
  exact differential_obstruction ha h₁ h₂ h₃ hB (offsets q) E hV₁.neg hV₂.neg hV₃.neg

end PairSums
