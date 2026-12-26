module

public import PairSums.MassDirections

@[expose] public section
/-! Any three cyclic pair summands and an energy constant become
three smooth ridges. Offsets need not be compatible, so the statement
also covers every change of chart origin. -/
noncomputable section
namespace PairSums
open Real
open scoped ContDiff


open scoped ENat

def pairFactor (B : Plane →ₗ[ℝ] Triple) (c : Triple) (E : ℝ)
    (g₁ g₂ g₃ : ℝ → ℝ) (X : Plane) :=
  E + g₁ (c.1 + (B X).2.1 - (B X).2.2) +
      g₂ (c.2.1 + (B X).2.2 - (B X).1) +
      g₃ (c.2.2 + (B X).1 - (B X).2.1)

variable {m₁ m₂ m₃ : ℝ} {B : Plane →ₗ[ℝ] Triple} {n : WithTop ℕ∞}

theorem pairFactor_ridges_full
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hB : Frame m₁ m₂ m₃ B)
    (c : Triple) (E : ℝ) {g₁ g₂ g₃ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ n g₁) (hg₂ : ContDiff ℝ n g₂) (hg₃ : ContDiff ℝ n g₃) :
    ∃ (u v w : Plane) (f g h : ℝ → ℝ), u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      u + v + w = 0 ∧ dot u v = -(1/m₃) ∧ dot v w = -(1/m₁) ∧ dot w u = -(1/m₂) ∧
      ContDiff ℝ n f ∧ ContDiff ℝ n g ∧ ContDiff ℝ n h ∧
      pairFactor B c E g₁ g₂ g₃ = (fun X => ridge u f X + ridge v g X + ridge w h X) := by
  obtain ⟨u,v,w,hu,hv,hw,hs,huv,hvw,hwu,eu,ev,ew⟩ := hB.directions h₁ h₂ h₃
  refine ⟨u,v,w,(fun t => E + g₁ (c.1+t)),(fun t => g₂ (c.2.1+t)),
    (fun t => g₃ (c.2.2+t)),hu,hv,hw,hs,huv,hvw,hwu,?_,?_,?_,?_⟩
  · exact contDiff_const.add (hg₁.comp (contDiff_const.add contDiff_id))
  · exact hg₂.comp (contDiff_const.add contDiff_id)
  · exact hg₃.comp (contDiff_const.add contDiff_id)
  funext X
  simp only [pairFactor,ridge,eu,ev,ew,add_sub_assoc]

theorem pairFactor_ridges
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hB : Frame m₁ m₂ m₃ B)
    (c : Triple) (E : ℝ) {g₁ g₂ g₃ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ n g₁) (hg₂ : ContDiff ℝ n g₂) (hg₃ : ContDiff ℝ n g₃) :
    ∃ (u v w : Plane) (f g h : ℝ → ℝ), u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      ContDiff ℝ n f ∧ ContDiff ℝ n g ∧ ContDiff ℝ n h ∧
      pairFactor B c E g₁ g₂ g₃ = (fun X => ridge u f X + ridge v g X + ridge w h X) := by
  obtain ⟨u,v,w,f,g,h,hu,hv,hw,_,_,_,_,hh⟩ :=
    pairFactor_ridges_full h₁ h₂ h₃ hB c E hg₁ hg₂ hg₃
  exact ⟨u,v,w,f,g,h,hu,hv,hw,hh⟩

end PairSums
