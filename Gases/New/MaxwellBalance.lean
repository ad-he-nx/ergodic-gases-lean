module

public import Gases.New.MaxwellBlocks

@[expose] public section
/-! Rounding and balancing all angular packets at each velocity. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r a M v : ℝ}

lemma booked_error (hr : 10 ≤ r) (ha : |a| ≤ 1) (hM : 0 ≤ M) (hv : |v| ≤ r^2)
    (R : Rule r a) (F : Probe) (t b : ℝ) :
    |(8*∑ i ∈ sectors r, (booked M r a i:ℝ)*duo F t v (R.x i)) +
      8*((extra M r a:ℝ)*duo F t v b) - 8*M*response F a t v| ≤
        400*r^3 + 8*M*(1/r) := by
  let L := ∑ i ∈ sectors r, share r a i * duo F t v (R.x i)
  have he := rounding M hM ha hr (f := fun i => duo F t v (R.x i))
    (B := 4+|v|) (fun _ => duo_bdd _ _ _ _)
  have hh : 0 < r := by linarith
  have hb : 4+|v| ≤ 2*r^2 := by nlinarith
  have he' := he.trans (mul_le_mul (residue M hM ha hr).2 hb
    (by positivity) (by positivity))
  have hd : |(extra M r a:ℝ)*duo F t v b| ≤ 10*r*(2*r^2) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (counts_exact M hM ha hr).2.2 ((duo_bdd _ _ _ _).trans hb)
      (abs_nonneg _) (by positivity)
  have hu : |M*L - M*response F a t v| ≤ M*(1/r) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left (R.estimate hr ha F t v) hM
  unfold L at hu
  rw [abs_le] at he' hd hu ⊢
  constructor <;> linarith [show 0 ≤ r^3 by positivity]

lemma angular_block (hr : 10 ≤ r) (ha : |a| ≤ 1) (hM : 0 ≤ M) (hv : |v| ≤ r^2) :
    Block (8*allot M) (8*(allot M:ℝ)*v^2)
      (fun t => 8*(M*(a/2))*cos (π/4)*cos (t*v))
      (fun F t => 8*M*response F a t v) (400*r^3 + 8*M*(1/r)) := by
  obtain ⟨R⟩ := make_rule hr ha
  obtain ⟨b,hb⟩ := R.remainder M hM ha hr
  have H := (roster (sectors r) (booked M r a) R.x v).add (squads (extra M r a) b v)
  have hc := (counts_exact M hM ha hr).1
  unfold headcount at hc
  rw [← Nat.mul_add,hc,show (8:ℝ)*((∑ i ∈ sectors r, booked M r a i : ℕ):ℝ)*v^2+
      8*(extra M r a:ℝ)*v^2 = 8*(allot M:ℝ)*v^2 by
    rw [← hc,Nat.cast_add]; ring] at H
  simp_rw [← add_mul,← mul_add,hb] at H
  apply H.weaken
  intro F t
  convert! booked_error hr ha hM hv R F t b using 1
  rw [zero_add,zero_add,mul_add]

end Gases.RingGas.Maxwell
