module

public import Gases.New.MaxwellSectors

@[expose] public section
/-! Simultaneous angular quadrature with positivity, exact share and
first cosine moment, and an error bound uniform in time and speed. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r a : ℝ}

structure Rule (r a : ℝ) where
  x : ℕ → ℝ
  near : ∀ i, x i ∈ confines r i
  moment : ∀ i, share r a i * cos (x i) =
    ∫ y in panel r i, density a y * cosine y ∂angular

lemma make_rule (hr : 10 ≤ r) (ha : |a| ≤ 1) : Nonempty (Rule r a) := by
  choose x hx hm using sector_moment hr ha
  exact ⟨x,hx,hm⟩

lemma mass_total (hr : 10 ≤ r) (a : ℝ) : ∑ i ∈ sectors r, share r a i = 1 :=
  (panel_sum hr (density_i a)).trans (density_total a)
lemma Rule.sum (R : Rule r a) (hr : 10 ≤ r) :
    ∑ i ∈ sectors r, share r a i * cos (R.x i) = a/2 := by
  simp_rw [R.moment]
  exact (panel_sum hr (ang_i ((density_cont a).mul cosine_cont))).trans (density_moment a)
lemma sectors_card (hr : 10 ≤ r) : ((sectors r).card:ℝ) ≤ 9*r := by
  rw [sectors,Finset.card_range,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ 8*r by linarith)]

lemma Rule.estimate (R : Rule r a) (hr : 10 ≤ r) (ha : |a| ≤ 1)
    (F : Probe) (t v : ℝ) :
    |(∑ i ∈ sectors r, share r a i * duo F t v (R.x i)) - response F a t v| ≤ 1/r := by
  have hi : Integrable (fun y => density a y * duo F t v y) angular :=
    ang_i ((density_cont a).mul (duo_cont F t v))
  change |(∑ i ∈ sectors r, _) - ∫ y, density a y * duo F t v y ∂angular| ≤ _
  rw [← panel_sum hr hi,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ i ∈ sectors r, share r a i * (1/r)) (Finset.sum_le_sum ?_) ?_
  · intro i _
    unfold share
    rw [← integral_mul_const,← integral_mul_const,← integral_sub
      ((density_i a).mul_const _).restrict hi.restrict,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((density_i a).mul_const _).restrict
    filter_upwards [ae_restrict_mem (panel_m r i)] with y hy
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (density_pos ha y)]
    exact mul_le_mul_of_nonneg_left
      ((duo_x F t v _ _).trans (panel_near hr hy (R.near i))) (density_pos ha _)
  · rw [← Finset.sum_mul,mass_total hr,one_mul]

end Gases.RingGas.Maxwell
