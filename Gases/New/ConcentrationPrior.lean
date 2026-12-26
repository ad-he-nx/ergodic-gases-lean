module

public import Gases.New.ConcentrationMGF

@[expose] public section
/-! The maximum of the two squared mode amplitudes has an exponential
tail in units of 1/n under independent uniform angles. -/
noncomputable section
namespace Gases.RingGas.Concentration
open Real Set MeasureTheory Filter
open scoped ENNReal

variable {n : ℕ} {k s : ℝ}

def stat (x : Positions n) := (n:ℝ) * max (power (lift x) 1) (power (lift x) 2)
def event (n : ℕ) (s : ℝ) := {x : Positions n | s ≤ stat x}

lemma stat_meas (n : ℕ) : Measurable (stat (n := n)) := by
  have hp (k : ℝ) : Measurable (fun x : Positions n => power (lift x) k) :=
    ((projection_meas k 0).pow_const (2:ℕ)).add
      ((projection_meas k (-(π/2))).pow_const (2:ℕ))
  exact measurable_const.mul ((hp 1).max (hp 2))

lemma event_meas (n : ℕ) (s : ℝ) : MeasurableSet (event n s) :=
  measurableSet_le measurable_const (stat_meas n)

lemma union_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B C : Set X} {b : ℝ} (hb : 0 ≤ b) (h : C ⊆ A ∪ B)
    (u : μ A ≤ ENNReal.ofReal b) (v : μ B ≤ ENNReal.ofReal b) :
    μ C ≤ ENNReal.ofReal (2*b) := by
  rw [two_mul,ENNReal.ofReal_add hb hb]
  exact ((measure_mono h).trans (measure_union_le _ _)).trans (add_le_add u v)

lemma phase_flip (x : Positions n) (k θ : ℝ) :
    projection k (θ+π) x = -projection k θ x := by
  simp only [projection,mode,← add_assoc,cos_add_pi,Finset.sum_neg_distrib,mul_neg]

lemma square_tail (hk : k = 1 ∨ k = 2) (n : ℕ) [NeZero n] (θ : ℝ) (hs : 0 ≤ s) :
    uniform n {x | s/2 ≤ (n:ℝ) * projection k θ x ^ 2} ≤
      ENNReal.ofReal (2*exp (-s/4)) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let t := √(s/2/n)
  have ht : 0 ≤ t := sqrt_nonneg _
  have he : t^2 = s/2/n := sq_sqrt (by positivity)
  have eq : -(n:ℝ)*t^2/2 = -s/4 := by rw [he]; field_simp; ring
  have tail (u : ℝ) := projection_tail hk n u ht
  simp_rw [eq] at tail
  refine union_bound (exp_pos _).le ?_ (tail θ) (tail (θ+π))
  intro x hx
  rw [mem_union,mem_setOf_eq,mem_setOf_eq,phase_flip]
  have hl := (div_le_iff₀ hn).mpr (show s/2 ≤ projection k θ x ^ 2 * n by
    rw [mul_comm]; exact hx)
  by_contra! h
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h.1) (show 0 < projection k θ x + t by linarith)]

lemma power_tail (hk : k = 1 ∨ k = 2) (n : ℕ) [NeZero n] (hs : 0 ≤ s) :
    uniform n {x | s ≤ (n:ℝ) * power (lift x) k} ≤ ENNReal.ofReal (4*exp (-s/4)) := by
  rw [show 4*exp (-s/4) = 2*(2*exp (-s/4)) by ring]
  refine union_bound (by positivity) ?_ (square_tail hk n 0 hs) (square_tail hk n (-(π/2)) hs)
  intro x hx
  simp only [mem_setOf_eq,power,mul_add] at hx
  simp only [mem_union,mem_setOf_eq,projection]
  by_contra! h
  linarith

theorem prior (n : ℕ) [NeZero n] (hs : 0 ≤ s) :
    uniform n (event n s) ≤ ENNReal.ofReal (8*exp (-s/4)) := by
  rw [show 8*exp (-s/4) = 2*(4*exp (-s/4)) by ring]
  refine union_bound (by positivity) ?_
    (power_tail (Or.inl rfl) n hs) (power_tail (Or.inr rfl) n hs)
  intro x hx
  change s ≤ (n:ℝ)*max _ _ at hx
  rw [mul_max_of_nonneg _ _ (by positivity),le_max_iff] at hx
  exact hx

lemma stat_le (x : Positions n) [NeZero n] : stat x ≤ n :=
  mul_le_of_le_one_right (Nat.cast_nonneg _) (max_le
    (power_bound _ _).2 (power_bound _ _).2)

end Gases.RingGas.Concentration
