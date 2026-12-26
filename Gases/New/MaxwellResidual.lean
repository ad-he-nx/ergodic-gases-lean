module

public import Gases.New.MaxwellAngles

@[expose] public section
/-! Rounding the angular masses and correcting the first harmonic using
only the residual count. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r a : ℝ} (M : ℝ)

def allot (M : ℝ) := ⌊M⌋₊+1
def booked (M r a : ℝ) (i : ℕ) := ⌊M*share r a i⌋₊
def headcount (M r a : ℝ) := ∑ i ∈ sectors r, booked M r a i
def extra (M r a : ℝ) := allot M - headcount M r a

lemma allot_low : M < allot M := by
  simpa only [allot,Nat.cast_add,Nat.cast_one] using! Nat.lt_floor_add_one M
lemma allot_hi (hM : 0 ≤ M) : (allot M:ℝ) ≤ M+1 := by
  simp only [allot,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le hM]

lemma reserved (hM : 0 ≤ M) (ha : |a| ≤ 1) (r : ℝ) (i : ℕ) :
    0 ≤ M*share r a i - booked M r a i ∧ M*share r a i - booked M r a i ≤ 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hM (mass_pos ha _ _))),
    by unfold booked; linarith [Nat.lt_floor_add_one (M*share r a i)]⟩

lemma residue (hM : 0 ≤ M) (ha : |a| ≤ 1) (hr : 10 ≤ r) :
    0 ≤ M-(headcount M r a:ℝ) ∧ M-(headcount M r a:ℝ) ≤ 9*r := by
  have he : M-(headcount M r a:ℝ) =
      ∑ i ∈ sectors r, (M*share r a i - booked M r a i) := by
    rw [headcount,Nat.cast_sum,Finset.sum_sub_distrib,← Finset.mul_sum,mass_total hr,mul_one]
  rw [he]
  refine ⟨Finset.sum_nonneg fun i _ => (reserved M hM ha r i).1,?_⟩
  apply (Finset.sum_le_sum (s := sectors r) (fun i _ => (reserved M hM ha r i).2)).trans
  simpa using! sectors_card hr

lemma counts_exact (hM : 0 ≤ M) (ha : |a| ≤ 1) (hr : 10 ≤ r) :
    headcount M r a + extra M r a = allot M ∧ 0 < (extra M r a:ℝ) ∧
    (extra M r a:ℝ) ≤ 10*r := by
  have he : (headcount M r a:ℝ) < allot M := by linarith [(residue M hM ha hr).1,allot_low M]
  have hn : headcount M r a < allot M := by exact_mod_cast he
  refine ⟨Nat.add_sub_of_le hn.le,?_,?_⟩
  · exact_mod_cast Nat.sub_pos_of_lt hn
  · rw [extra,Nat.cast_sub hn.le]
    linarith [allot_hi M hM,(residue M hM ha hr).2]

lemma rounding (hM : 0 ≤ M) (ha : |a| ≤ 1) (hr : 10 ≤ r)
    {f : ℕ → ℝ} {B : ℝ} (hb : ∀ i, |f i| ≤ B) :
    |M*(∑ i ∈ sectors r, share r a i * f i) -
      ∑ i ∈ sectors r, (booked M r a i:ℝ)*f i| ≤ (M-headcount M r a)*B := by
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ i ∈ sectors r, (M*share r a i - booked M r a i)*B)
  · apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (reserved M hM ha r i).1]
    exact mul_le_mul_of_nonneg_left (hb i) (reserved M hM ha r i).1
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,mass_total hr,mul_one,
    headcount,Nat.cast_sum]

lemma Rule.remainder (hM : 0 ≤ M) (ha : |a| ≤ 1) (hr : 10 ≤ r) (R : Rule r a) :
    ∃ b : ℝ, (∑ i ∈ sectors r, (booked M r a i:ℝ) * cos (R.x i)) +
      extra M r a * cos b = M*(a/2) := by
  have hd := (counts_exact M hM ha hr).2.1
  have he := (counts_exact M hM ha hr).1
  let c := ∑ i ∈ sectors r, (booked M r a i:ℝ) * cos (R.x i)
  have hc : |M*(a/2) - c| ≤ extra M r a := by
    have H := rounding M hM ha hr (f := fun i => cos (R.x i)) (B := 1) (fun _ => abs_cos_le_one _)
    rw [R.sum hr,mul_one] at H
    exact H.trans (by linarith [allot_low M,show (headcount M r a:ℝ) + extra M r a = allot M by exact_mod_cast he])
  have hb : |(M*(a/2)-c)/(extra M r a:ℝ)| ≤ 1 := by
    rw [abs_div,abs_of_pos hd]; exact div_le_one_of_le₀ hc hd.le
  refine ⟨arccos ((M*(a/2)-c)/(extra M r a:ℝ)),?_⟩
  rw [cos_arccos (abs_le.mp hb).1 (abs_le.mp hb).2,mul_div_cancel₀ _ hd.ne']
  exact add_sub_cancel _ _

end Gases.RingGas.Maxwell
