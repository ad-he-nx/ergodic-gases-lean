module

public import PairSums.Obstruction
public import PairSums.MassResult
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PairSums
open Real Set
open scoped ContDiff
set_option maxHeartbeats 600000
variable {a C : ℝ} {u v w : Plane}

variable {m₁ m₂ m₃ : ℝ} {B : Plane →ₗ[ℝ] Triple}

theorem obstruction (ha : 0 < a) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hB : Frame m₁ m₂ m₃ B) (c : Triple) (E : ℝ) {g₁ g₂ g₃ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂) (hg₃ : ContDiff ℝ ∞ g₃) :
    ¬ Matches3 (pairFactor B c E g₁ g₂ g₃) C a ∧
    (Matches2 (pairFactor B c E g₁ g₂ g₃) C a → m₁ = m₂ ∧ m₂ = m₃) := by
  obtain ⟨u,v,w,f,g,h,hu,hv,hw,hs,huv,hvw,hwu,hf,hg,hh,eq⟩ :=
    pairFactor_ridges_full h₁ h₂ h₃ hB c E hg₁ hg₂ hg₃
  change pairFactor B c E g₁ g₂ g₃ = ridge u f + ridge v g + ridge w h at eq
  rw [eq]
  refine ⟨ridge_obstruction ha hu hv hw hf hg hh,?_⟩
  intro H
  have luv : dot u v < 0 := by rw [huv]; exact neg_neg_of_pos (by positivity)
  have lvw : dot v w < 0 := by rw [hvw]; exact neg_neg_of_pos (by positivity)
  have lwu : dot w u < 0 := by rw [hwu]; exact neg_neg_of_pos (by positivity)
  have s' : v+w+u = 0 := by rw [add_comm _ u, ← add_assoc,hs]
  have H' : Matches2 (ridge v g + ridge w h + ridge u f) C a := by
    rw [add_comm _ (ridge u f),← add_assoc]
    exact H
  have e := second_dot ha hs luv lvw lwu hf hg hh H
  have d := second_dot ha s' lvw lwu luv hg hh hf H'
  rw [hwu,huv] at e
  rw [huv,hvw] at d
  simp only [neg_inj,one_div,inv_inj] at e d
  exact ⟨d.symm.trans e.symm,e⟩

end PairSums
