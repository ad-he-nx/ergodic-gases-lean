module

public import Gases.Models

public import Gases.New.RingTransport
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section
/-! Sampling labelled particles with and without replacement.  The two laws
agree conditionally on distinct labels.  Counting discarded tuples gives the
bound for all bounded real observables, including nonsymmetric observables. -/

noncomputable section
namespace Gases.RingGas
open Finset

def sampleAll {k n : ℕ} (f : (Fin k → Fin n) → ℝ) : ℝ :=
  (Fintype.card (Fin k → Fin n) : ℝ)⁻¹ * ∑ i, f i

private lemma discarded_count {k n : ℕ} (hkn : k ≤ n) :
    2 * ((n:ℝ)^k - n.descFactorial k) * n ≤ (k:ℝ)*(k-1)*(n:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.le_of_succ_le hkn
    have d : (n.descFactorial k : ℝ) ≤ (n:ℝ)^k := by
      exact_mod_cast Nat.descFactorial_le_pow n k
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h, Nat.cast_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right (ih h) (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left d (show 0 ≤ (k:ℝ)*n by positivity)]

private lemma deviation_sum {α : Type*} (s : Finset α) (f : α → ℝ) {B : ℝ}
    (hf : ∀ i, |f i| ≤ B) : |∑ i ∈ s, f i| ≤ (s.card:ℝ) * B := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, B := sum_le_sum fun i _ => hf i
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem sample_difference {k n : ℕ} [NeZero n] (hkn : k ≤ n)
    (f : (Fin k → Fin n) → ℝ) {B : ℝ} (hf : ∀ i, |f i| ≤ B) :
    |sampleDistinct f - sampleAll f| ≤ ((k:ℝ)*(k-1)/n)*B := by
  classical
  let e : (Fin k ↪ Fin n) ↪ (Fin k → Fin n) :=
    ⟨fun i => i, fun _ _ h => DFunLike.coe_injective h⟩
  let s := univ.map e
  have hc : s.card = n.descFactorial k := by
    simp only [s, card_map, card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
  have ha : Fintype.card (Fin k → Fin n) = n^k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hd : (s.card:ℝ) * sampleDistinct f = ∑ i ∈ s, f i := by
    have hs : (s.card:ℝ) ≠ 0 := by
      rw [hc]
      exact_mod_cast (Nat.descFactorial_pos.mpr hkn).ne'
    rw [sampleDistinct, show Fintype.card (Fin k ↪ Fin n) = s.card from
      (by simp only [s, card_map, card_univ]), ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    rw [show s = univ.map e from rfl, sum_map]
    rfl
  have hs : |sampleDistinct f| ≤ B := by
    have hp : (0:ℝ) < s.card := by
      rw [hc]
      exact_mod_cast Nat.descFactorial_pos.mpr hkn
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [← abs_of_pos hp, ← abs_mul, hd, abs_of_pos hp]
    exact deviation_sum s f hf
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht : (0:ℝ) < (n:ℝ)^k := by positivity
  have hm : (n:ℝ)^k * (sampleDistinct f - sampleAll f) =
      ∑ i ∈ sᶜ, (sampleDistinct f - f i) := by
    rw [mul_sub, sampleAll, ha, Nat.cast_pow, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul,
      ← s.sum_add_sum_compl f, ← hd, sum_sub_distrib, sum_const, nsmul_eq_mul,
      card_compl, Nat.cast_sub (card_le_univ s), ha, Nat.cast_pow]
    ring
  have hb : 0 ≤ B := (abs_nonneg _).trans hs
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    _ = |∑ i ∈ sᶜ, (sampleDistinct f - f i)| := by
      rw [← hm, abs_mul, abs_of_pos ht]
    _ ≤ (sᶜ.card:ℝ) * (2*B) := deviation_sum _ _ fun i =>
      (abs_sub _ _).trans (by linarith only [hs,hf i])
    _ = (2 * ((n:ℝ)^k - n.descFactorial k) * n / n) * B := by
      rw [card_compl, Nat.cast_sub (card_le_univ s), ha, Nat.cast_pow, hc,
        mul_div_cancel_right₀ _ hn.ne']
      ring
    _ ≤ ((k:ℝ)*(k-1)*(n:ℝ)^k / n) * B :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (discarded_count hkn) hn.le) hb
    _ = _ := by ring

end Gases.RingGas
