module

public import Gases.Models

public import PairSums.JetBase
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! The relative plane is represented in the original coordinates.
Its inner product includes the three masses. No choice of orientation
or ordering of a basis is built into the frame hypothesis. -/
noncomputable section
namespace PairSums
open Real
open scoped ContDiff

def relative : Triple →ₗ[ℝ] Plane where
  toFun x := (x.1-x.2.2,x.2.1-x.2.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

variable {m₁ m₂ m₃ : ℝ} {B : Plane →ₗ[ℝ] Triple}

lemma relative_injective (h : 0 < m₁+m₂+m₃) {x y : Triple}
    (hx : center m₁ m₂ m₃ x = 0) (hy : center m₁ m₂ m₃ y = 0)
    (he : relative x = relative y) : x = y := by
  have h₁ : x.1-x.2.2 = y.1-y.2.2 := congrArg Prod.fst he
  have h₂ : x.2.1-x.2.2 = y.2.1-y.2.2 := congrArg Prod.snd he
  have hz : (m₁+m₂+m₃)*(x.2.2-y.2.2) = 0 := by
    unfold center at hx hy
    linear_combination hx - hy - m₁*h₁ - m₂*h₂
  have ht := (mul_eq_zero.mp hz).resolve_left h.ne'
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

lemma Frame.injective (hB : Frame m₁ m₂ m₃ B) : Function.Injective B := by
  intro X Y h
  have hu := hB.isometric (X-Y) (X-Y)
  rw [map_sub,h,sub_self] at hu
  simp only [massDot,dot,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,
    Prod.fst_sub,Prod.snd_sub] at hu
  exact Prod.ext (by nlinarith [sq_nonneg (X.2-Y.2)]) (by nlinarith [sq_nonneg (X.1-Y.1)])

lemma Frame.onto (hB : Frame m₁ m₂ m₃ B)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (x : Triple) (hx : center m₁ m₂ m₃ x = 0) : ∃ X, B X = x := by
  have h : 0 < m₁ + m₂ + m₃ := by positivity
  have hi : Function.Injective (relative.comp B) := fun X Y hxy =>
    hB.injective (relative_injective h (hB.zeroCenter X) (hB.zeroCenter Y) hxy)
  obtain ⟨X,hX⟩ := LinearMap.surjective_of_injective hi (relative x)
  exact ⟨X,relative_injective h (hB.zeroCenter X) hx hX⟩

lemma Frame.parametrizes (hB : Frame m₁ m₂ m₃ B)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (x : Triple) : center m₁ m₂ m₃ x = 0 ↔ ∃! X, B X = x := by
  constructor
  · intro hx
    obtain ⟨X,hX⟩ := hB.onto h₁ h₂ h₃ x hx
    exact ⟨X,hX,fun Y hY => hB.injective (hY.trans hX.symm)⟩
  rintro ⟨X,rfl,_⟩
  exact hB.zeroCenter X

end PairSums
