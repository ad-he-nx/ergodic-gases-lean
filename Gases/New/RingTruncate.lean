module

public import Gases.New.RingRound
public import Gases.New.RingTail

@[expose] public section
/-! Quadrature with clipped frequencies. Heavy velocity tails need few labels.
Every retained frequency, including the fallback frequency 1, is odd. -/
noncomputable section
namespace Gases.RingGas
open Real Set Finset
variable {n r : ℕ}

private def innerSet (r : ℕ) :=
  (range (order r + 1)).filter fun j => |stepVal (order r) j| ≤ cutoff r

private lemma inner_size (r : ℕ) : (innerSet r).card ≤ 8*r^3 + 1 := by
  by_cases h : (innerSet r).Nonempty
  · let i := (innerSet r).min' h
    have hi : |stepVal (order r) i| ≤ cutoff r :=
      (mem_filter.mp (min'_mem _ h)).2
    have hsub : innerSet r ⊆ Finset.Icc i (i + 8*r^3) := by
      intro j hj
      refine Finset.mem_Icc.mpr ⟨min'_le _ j hj,?_⟩
      have hj' : |stepVal (order r) j| ≤ cutoff r := (mem_filter.mp hj).2
      have hh : (j:ℝ) ≤ (i:ℝ)+8*(r:ℝ)^3 := by
        have h1 := (abs_le.mp hj').2
        have h2 := (abs_le.mp hi).1
        unfold stepVal cutoff at h1 h2
        linarith
      exact_mod_cast hh
    apply (Finset.card_le_card hsub).trans
    rw [Nat.card_Icc]; omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private lemma nonneg_exponents (hr : 1 ≤ r) (a b : ℕ) (h : a ≤ b) :
    (r:ℝ)^a ≤ (r:ℝ)^b :=
  pow_le_pow_right₀ (by exact_mod_cast hr) h

lemma frequency_sum_bound (hr : 1 ≤ r) :
    ∑ j ∈ range (order r + 1), frequency r j ^ 2 ≤ 580*(r:ℝ)^9 := by
  have he (j : ℕ) : frequency r j ^ 2 ≤
      (if |stepVal (order r) j| ≤ cutoff r then cutoff r ^ 2 else 0) + 1 := by
    unfold frequency
    split
    · rename_i h
      simpa only [sq_abs] using! (pow_le_pow_left₀ (abs_nonneg _) h 2).trans
        (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    · norm_num
  apply (sum_le_sum (fun j _ => he j)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  have hc : ((innerSet r).card:ℝ) ≤ 8*(r:ℝ)^3+1 := by exact_mod_cast inner_size r
  have hb := mul_le_mul_of_nonneg_right hc (sq_nonneg (cutoff r))
  unfold innerSet at hb
  unfold cutoff at hb ⊢
  linarith [(order_bound hr).2,nonneg_exponents hr 0 9 (by decide),
    nonneg_exponents hr 6 9 (by decide),nonneg_exponents hr 4 9 (by decide)]

lemma clipped_energy (hr : 1 ≤ r) (hn : 4096*r^5 ≤ n) {p : ℕ → ℝ} (hp : Walk (order r) p) :
    ∑ j ∈ range (order r+1), 8 * (counts n p j:ℝ) * frequency r j ^ 2 ≤
      2*(n:ℝ)*order r := by
  have hb (j : ℕ) : 8 * (counts n p j:ℝ) * frequency r j ^ 2 ≤
      8*((n:ℝ)/12) * (p j * stepVal (order r) j ^ 2) + 8 * frequency r j ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_right (count_bounds (n := n) hp j).2 (sq_nonneg (frequency r j))
    have h₂ := mul_le_mul_of_nonneg_left (frequency_sq r j) (mul_nonneg
      (Nat.cast_nonneg (α := ℝ) n) (hp.pos j))
    linarith
  apply (sum_le_sum (fun j _ => hb j)).trans
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp.square]
  have hl : 4096*(r:ℝ)^5 ≤ n := by exact_mod_cast hn
  have hh := mul_le_mul hl (order_bound hr).1 (by positivity) (Nat.cast_nonneg n)
  linarith [frequency_sum_bound hr,show 0 ≤ (r:ℝ)^9 by positivity]

lemma clipped_space (hr : 1 ≤ r) (hn : 4096*r^5 ≤ n) {p : ℕ → ℝ} (hp : Walk (order r) p) :
    8 * (∑ j ∈ range (order r+1), counts n p j) + 14 ≤ n := by
  have hb : ∑ j ∈ range (order r+1), (counts n p j : ℝ) ≤
      ∑ j ∈ range (order r+1), ((n:ℝ)/12 * p j + 1) :=
    sum_le_sum (fun j _ => (count_bounds hp j).2)
  rw [sum_add_distrib,← Finset.mul_sum,hp.total] at hb
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] at hb
  have hl : 4096*(r:ℝ)^5 ≤ n := by exact_mod_cast hn
  have he : 8*(∑ j ∈ range (order r+1), (counts n p j : ℝ)) + 14 ≤ n := by
    linarith [(order_bound hr).2,nonneg_exponents hr 0 5 (by decide),
      nonneg_exponents hr 4 5 (by decide)]
  exact_mod_cast he

lemma kinetic_fill {l : ℕ} {z : State l} {E : ℝ} {F : ℝ → ℝ} (hb : Beam z E F)
    (h : l+14 ≤ n) (he : E ≤ n) : ∃ y : State n, Beam y n F := by
  obtain ⟨w,hw⟩ := packet 0 (√(((n:ℝ)-E)/8)) le_rfl (by norm_num)
  rw [sq_sqrt (div_nonneg (sub_nonneg.mpr he) (by norm_num))] at hw
  have hh := hb.joined hw
  simp only [mul_zero,zero_mul,add_zero] at hh
  rw [show E+8*(((n:ℝ)-E)/8)=n by ring] at hh
  exact fill hh (by omega)

def transform (r : ℕ) (p : ℕ → ℝ) (s : ℝ) :=
  ∑ j ∈ range (order r+1), p j * cos (s * frequency r j)

def scale (r : ℕ) := √(2*(order r:ℝ))
def duration (r : ℕ) := π/2 * scale r

lemma scale_pos (r : ℕ) : 0 < scale r := by unfold scale order; positivity
lemma scale_sq (r : ℕ) : scale r ^ 2 = 2*(order r:ℝ) := sq_sqrt (by positivity)
lemma duration_pos (r : ℕ) : 0 < duration r := mul_pos pi_div_two_pos (scale_pos _)

theorem clipped_profile (hr : 1 ≤ r) (hn : 4096*r^5 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/2) {p : ℕ → ℝ} (hp : Walk (order r) p) :
    ∃ z : State n, Beam z n (fun s => n*(ε/2)*transform r p (s/scale r)) := by
  let v (j : ℕ) := frequency r j / scale r
  let a (j : ℕ) := (n:ℝ)*(ε/2)*p j/(8*counts n p j)
  have hc (j : ℕ) : 0 < (counts n p j:ℝ) :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (hp.pos j)) (count_bounds hp j).1
  have ha (j : ℕ) : a j ∈ Set.Icc (0:ℝ) (1/2) := by
    have hp0 := hp.pos j
    have hpos := hc j
    constructor
    · unfold a; positivity
    rw [show a j = _ from rfl,div_le_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_right hε' (mul_nonneg (Nat.cast_nonneg n) hp0)
    linarith [(count_bounds (n := n) hp j).1]
  obtain ⟨z,hz⟩ := assemble (counts n p) a v ha (order r + 1)
  have ht : (fun s : ℝ => ∑ j ∈ range (order r+1), 8*(counts n p j:ℝ)*a j*cos (s*v j)) =
      (fun s => (n:ℝ)*(ε/2)*transform r p (s/scale r)) := by
    funext s
    rw [transform,mul_sum]
    apply sum_congr rfl
    intro j _
    have hj := hc j
    unfold a v
    rw [show s * (frequency r j / scale r) = s/scale r * frequency r j by ring]
    field_simp
  rw [ht] at hz
  apply kinetic_fill hz (clipped_space hr hn hp)
  have h (j : ℕ) : 8*(counts n p j:ℝ)*v j^2 =
      (8*(counts n p j:ℝ)*frequency r j^2)/(scale r)^2 := by
    unfold v
    rw [div_pow,mul_div_assoc]
  simp_rw [h]
  rw [← sum_div,div_le_iff₀ (pow_pos (scale_pos r) 2),scale_sq]
  linarith [clipped_energy hr hn hp]

end Gases.RingGas
