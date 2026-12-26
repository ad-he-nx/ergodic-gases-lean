module

public import Gases.New.MaxwellLongScale

@[expose] public section
/-! Rounding the angular oscillation of the probe avoids a factor R in the cumulative error. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (g : Scale) {a M v : ℝ}

lemma booked_error (ha : |a| ≤ 1) (hM : 0 ≤ M) (hv : |v| ≤ g.R)
    (Q : Rule g.q a) (F : Probe) (t b : ℝ) :
    |(8*∑ i ∈ sectors g.q, (booked M g.q a i:ℝ)*duo F t v (Q.x i)) +
      8*((extra M g.q a:ℝ)*duo F t v b) - 8*M*response F a t v| ≤
        400*g.R^2 + 8*M*(1/g.q) := by
  let c := duo F t v b
  have hr := q10 g
  have he := rounding M hM ha hr (f := fun i => duo F t v (Q.x i) - c)
    (B := 4) (fun i => (duo_x F t v _ _).trans ((angle_bound _ _).trans Real.pi_lt_four.le))
  simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mass_total hr,one_mul] at he
  have hh : ∑ i ∈ sectors g.q, (booked M g.q a i:ℝ) = headcount M g.q a := by
    rw [headcount,Nat.cast_sum]
  rw [hh] at he
  have hc : (headcount M g.q a:ℝ) + extra M g.q a = allot M := by
    exact_mod_cast (counts_exact M hM ha hr).1
  have hd : |((allot M:ℝ)-M)*c| ≤ 4+g.R := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (allot_low M).le)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (by linarith [allot_hi M hM])).trans
    exact (duo_bdd _ _ _ _).trans (add_le_add le_rfl hv)
  have hu := mul_le_mul_of_nonneg_left (Q.estimate hr ha F t v) hM
  rw [←abs_of_nonneg hM,←abs_mul,abs_of_nonneg hM] at hu
  rw [abs_le] at he hd hu ⊢
  unfold c at *
  constructor <;> linarith [congrArg (· * duo F t v b) hc,(residue M hM ha hr).2,
    g.upper,show g.R ≤ g.R^2 by nlinarith [R1 g],one_le_pow₀ (R1 g) (n:=2)]

lemma angular_block (ha : |a| ≤ 1) (hM : 0 ≤ M) (hv : |v| ≤ g.R) :
    Block (8*allot M) (8*(allot M:ℝ)*v^2)
      (fun t => 8*(M*(a/2))*cos (π/4)*cos (t*v))
      (fun F t => 8*M*response F a t v) (400*g.R^2 + 8*M*(1/g.q)) := by
  have hr := q10 g
  obtain ⟨R⟩ := make_rule hr ha
  obtain ⟨b,hb⟩ := R.remainder M hM ha hr
  have H := (roster (sectors g.q) (booked M g.q a) R.x v).add (squads (extra M g.q a) b v)
  have hc := (counts_exact M hM ha hr).1
  unfold headcount at hc
  rw [← Nat.mul_add,hc,show (8:ℝ)*((∑ i ∈ sectors g.q, booked M g.q a i : ℕ):ℝ)*v^2+
      8*(extra M g.q a:ℝ)*v^2 = 8*(allot M:ℝ)*v^2 by
    rw [← hc,Nat.cast_add]; ring] at H
  simp_rw [← add_mul,← mul_add,hb] at H
  apply H.weaken
  intro F t
  convert! booked_error g ha hM hv R F t b using 1
  rw [zero_add,zero_add,mul_add]

end Gases.RingGas.Maxwell.Long
