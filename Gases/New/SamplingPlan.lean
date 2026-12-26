module

public import Gases.New.RingTransport

@[expose] public section
/-! Independent sampling with replacement. Take the product of a
one-particle transport plan, compute its two marginals exactly, and
charge the one-particle cost once for each sample coordinate. -/
noncomputable section
namespace Gases.RingGas
open Finset
variable {n m k : ℕ}

private def jointWeight (P : Plan n m) (i : Fin k → Fin n) (j : Fin k → Fin m) :=
  ∏ s, P.w (i s,j s)

private lemma joint_left (P : Plan n m) (i : Fin k → Fin n) :
    (∑ j, jointWeight P i j) = (Fintype.card (Fin k → Fin n) : ℝ)⁻¹ := by
  unfold jointWeight
  rw [←Fintype.prod_sum (fun s j => P.w (i s,j))]
  simp [P.row]

private lemma joint_right (P : Plan n m) (j : Fin k → Fin m) :
    (∑ i, jointWeight P i j) = (Fintype.card (Fin k → Fin m) : ℝ)⁻¹ := by
  unfold jointWeight
  rw [←Fintype.prod_sum (fun s i => P.w (i,j s))]
  simp [P.col]

private lemma joint_difference (P : Plan n m)
    (g : (Fin k → Fin n) → ℝ) (h : (Fin k → Fin m) → ℝ) :
    (Fintype.card (Fin k → Fin n) : ℝ)⁻¹ * ∑ i, g i -
    (Fintype.card (Fin k → Fin m) : ℝ)⁻¹ * ∑ j, h j =
      ∑ i, ∑ j, jointWeight P i j * (g i - h j) := by
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  · rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [←sum_mul,joint_left]
  · rw [sum_comm,mul_sum]
    exact sum_congr rfl fun j _ => by rw [←sum_mul,joint_right]

private lemma joint_coordinate [NeZero n] (P : Plan n m) (s : Fin k)
    (f : Edge n m → ℝ) :
    (∑ i, ∑ j, jointWeight P i j * f (i s,j s)) = P.avg f := by
  let A (r : Fin k) (v : Fin n) (w : Fin m) :=
    P.w (v,w) * (if r = s then f (v,w) else 1)
  have row (r : Fin k) : (∑ v, ∑ w, A r v w) = if r = s then P.avg f else 1 := by
    by_cases h : r = s
    · simp [A,h,Plan.avg,Fintype.sum_prod_type]
    · have e := P.const 1
      rw [Plan.avg,Fintype.sum_prod_type] at e
      simpa [A,h] using! e
  have E : (∏ r, ∑ v, ∑ w, A r v w) = P.avg f := by simp [row]
  rw [Fintype.prod_sum (fun r v => ∑ w, A r v w)] at E
  refine Eq.trans ?_ E
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_sum (fun r w => A r (i r) w)]
  refine sum_congr rfl fun j _ => ?_
  simp only [A,jointWeight,prod_mul_distrib]
  simp

private lemma joint_total [NeZero n] (P : Plan n m) (f : Edge n m → ℝ) :
    (∑ i : Fin k → Fin n, ∑ j, jointWeight P i j * ∑ s, f (i s,j s)) =
      (k:ℝ) * P.avg f := by
  simp only [mul_sum]
  have E (i : Fin k → Fin n) :
      (∑ j : Fin k → Fin m, ∑ s, jointWeight P i j * f (i s,j s)) =
        ∑ s, ∑ j, jointWeight P i j * f (i s,j s) := sum_comm
  simp only [E]
  rw [sum_comm]
  simp [joint_coordinate P _ f]

private lemma joint_test [NeZero n] (P : Plan n m) (p : Gas n) (q : Gas m)
    (g : (Fin k → Fin n) → ℝ) (h : (Fin k → Fin m) → ℝ)
    {L : ℝ} (test : ∀ i j, |g i - h j| ≤ L * ∑ s,
      (dist (p.1 (i s)) (q.1 (j s)) + |p.2 (i s) - q.2 (j s)|)) :
    |(Fintype.card (Fin k → Fin n):ℝ)⁻¹ * ∑ i, g i -
      (Fintype.card (Fin k → Fin m):ℝ)⁻¹ * ∑ j, h j| ≤ k * L * P.cost p q := by
  let f (e : Edge n m) := dist (p.1 e.1) (q.1 e.2) + |p.2 e.1 - q.2 e.2|
  rw [joint_difference P]
  calc
    _ ≤ ∑ i : Fin k → Fin n, ∑ j, L * (jointWeight P i j * ∑ s, f (i s,j s)) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      have pos : 0 ≤ jointWeight P i j := prod_nonneg fun _ _ => P.pos _
      rw [abs_mul,abs_of_nonneg pos,mul_left_comm L]
      exact mul_le_mul_of_nonneg_left (test i j) pos
    _ = _ := by
      simp only [←mul_sum]
      rw [joint_total P f,Plan.cost]
      unfold f
      ring

/-- A Lipschitz bound in the sum of the coordinate costs gives a bound
for the difference of the two uniform product expectations. -/
theorem product_test [NeZero n] [NeZero m] (p : Gas n) (q : Gas m)
    (g : (Fin k → Fin n) → ℝ) (h : (Fin k → Fin m) → ℝ)
    {L : ℝ} (hl : 0 < L)
    (test : ∀ i j, |g i - h j| ≤ L * ∑ s,
      (dist (p.1 (i s)) (q.1 (j s)) + |p.2 (i s) - q.2 (j s)|)) :
    |(Fintype.card (Fin k → Fin n):ℝ)⁻¹ * ∑ i, g i -
      (Fintype.card (Fin k → Fin m):ℝ)⁻¹ * ∑ j, h j| ≤ k * L * W₁ p q := by
  by_cases hk : k = 0
  · simpa only [hk,Nat.cast_zero,zero_mul] using!
      joint_test (Classical.arbitrary (Plan n m)) p q g h test
  have pos : 0 < (k:ℝ) * L := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hl
  rw [mul_comm _ (W₁ p q),←div_le_iff₀ pos]
  refine le_ciInf fun P => (div_le_iff₀ pos).mpr ?_
  rw [mul_comm (P.cost p q)]
  exact joint_test P p q g h test

end Gases.RingGas
