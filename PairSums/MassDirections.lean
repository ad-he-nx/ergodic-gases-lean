module

public import PairSums.MassBase

@[expose] public section
/-! The three gradients in the mass metric and their inner products
in an arbitrary orthonormal chart of the relative plane. -/
noncomputable section
namespace PairSums
open Real
open scoped ContDiff


variable {m₁ m₂ m₃ : ℝ} {B : Plane →ₗ[ℝ] Triple}

theorem Frame.directions (hB : Frame m₁ m₂ m₃ B)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    ∃ u v w : Plane, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ u + v + w = 0 ∧
      dot u v = -(1/m₃) ∧ dot v w = -(1/m₁) ∧ dot w u = -(1/m₂) ∧
      (∀ X, dot u X = (B X).2.1 - (B X).2.2) ∧
      (∀ X, dot v X = (B X).2.2 - (B X).1) ∧
      (∀ X, dot w X = (B X).1 - (B X).2.1) := by
  obtain ⟨u,hu⟩ := hB.onto h₁ h₂ h₃ (0,1/m₂,-(1/m₃)) (by
    simp [center,mul_neg,h₂.ne',h₃.ne'])
  obtain ⟨v,hv⟩ := hB.onto h₁ h₂ h₃ (-(1/m₁),0,1/m₃) (by
    simp [center,mul_neg,h₁.ne',h₃.ne'])
  obtain ⟨w,hw⟩ := hB.onto h₁ h₂ h₃ (1/m₁,-(1/m₂),0) (by
    simp [center,mul_neg,h₁.ne',h₂.ne'])
  have hu' (X) : dot u X = (B X).2.1 - (B X).2.2 := by
    rw [← hB.isometric,hu]
    simp [massDot,mul_neg,h₂.ne',h₃.ne',sub_eq_add_neg]
  have hv' (X) : dot v X = (B X).2.2 - (B X).1 := by
    rw [← hB.isometric,hv]
    simp [massDot,mul_neg,h₁.ne',h₃.ne',sub_eq_add_neg,add_comm]
  have hw' (X) : dot w X = (B X).1 - (B X).2.1 := by
    rw [← hB.isometric,hw]
    simp [massDot,mul_neg,h₁.ne',h₂.ne',sub_eq_add_neg]
  refine ⟨u,v,w,?_,?_,?_,?_,?_,?_,?_,hu',hv',hw'⟩
  · intro h
    have hh := hu' u
    rw [hu,h] at hh
    simp only [dot,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero] at hh
    have : 0 < 1/m₂ + 1/m₃ := by positivity
    linarith
  · intro h
    have hh := hv' v
    rw [hv,h] at hh
    simp only [dot,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero] at hh
    have : 0 < 1/m₃ + 1/m₁ := by positivity
    linarith
  · intro h
    have hh := hw' w
    rw [hw,h] at hh
    simp only [dot,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero] at hh
    have : 0 < 1/m₁ + 1/m₂ := by positivity
    linarith
  · apply hB.injective
    rw [map_add,map_add,hu,hv,hw,map_zero]
    ext <;> simp
  · simp [hu',hv]
  · simp [hv',hw]
  · simp [hw',hu]

end PairSums
