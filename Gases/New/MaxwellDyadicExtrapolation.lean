module

public import Gases.New.RingHarmonics

@[expose] public section
/-! Backwards extrapolation for exponential sums with unit roots.
Each differencing step removes one root without dividing by frequency
gaps. This applies to repeated as well as distinct velocities. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Turan
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology

variable {ι : Type*} [DecidableEq ι] (w : ι → ℂ) (s : Finset ι)

def wave (z : ι → ℂ) (j : ℕ) := ∑ i ∈ s, z i * w i ^ j

omit [DecidableEq ι] in
lemma shift (z : ι → ℂ) (j : ℕ) :
    wave w s (fun i => z i*w i) j = wave w s z (j+1) := by
  simp only [wave,pow_succ',mul_assoc]

lemma difference {i : ι} (hi : i ∉ s) (z : ι → ℂ) (j : ℕ) :
    wave w s (fun k => z k * (w i - w k)) j =
      w i * wave w (insert i s) z j - wave w (insert i s) z (j+1) := by
  rw [←shift]
  simp only [wave,Finset.sum_insert hi,mul_add]
  rw [show w i * (z i * w i^j) = z i * w i * w i^j by ring,
    add_sub_add_left_eq_sub,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma extrapolate (hw : ∀ i, ‖w i‖ = 1) (z : ι → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (d : ℕ) (h : ∀ j ∈ Icc d (d+s.card), ‖wave w s z j‖ ≤ E) :
    ‖wave w s z 0‖ ≤ 4^s.card * 2^d * E := by
  induction s using Finset.induction_on generalizing z E d with
  | empty => simp [wave];positivity
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at h ⊢
    induction d generalizing z with
    | zero =>
      apply (h 0 ⟨le_rfl,by omega⟩).trans
      rw [pow_zero,mul_one]
      exact le_mul_of_one_le_left hE (one_le_pow₀ (by norm_num))
    | succ d hd =>
      have h₁ := hd (fun k => z k * w k) (fun j hj => by
        rw [shift]
        exact h _ ⟨by linarith [hj.1],by linarith [hj.2]⟩)
      rw [shift] at h₁
      have h₂ := ih (fun k => z k * (w i - w k)) (add_nonneg hE hE) (d+1)
        (fun j hj => by
          rw [difference _ _ hi]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul,hw,one_mul]
            exact h _ ⟨hj.1,by linarith [hj.2]⟩
          exact h _ ⟨by linarith [hj.1],by linarith [hj.2]⟩)
      rw [difference _ _ hi] at h₂
      rw [show ‖wave w (insert i s) z 0‖ =
        ‖w i * wave w (insert i s) z 0‖ by rw [norm_mul,hw,one_mul]]
      apply (norm_le_norm_sub_add _ (wave w (insert i s) z (0+1))).trans
      apply (add_le_add h₂ h₁).trans_eq
      rw [pow_succ,pow_succ]
      ring

end Gases.RingGas.Maxwell.Turan
