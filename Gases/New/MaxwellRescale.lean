module

public import Gases.New.MaxwellEmpirical

@[expose] public section
/-! Quantitative projection onto the energy and momentum shell for every
sample satisfying the terminal prescription. The final change of total
angle costs at most an additional π/N. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε T κ d : ℝ} {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma available_near {x : Vec n} (hk : Small κ) (hd : 0 ≤ d) (hd' : d ≤ 1/100)
    (hu : ∀ {k : ℝ}, k=1 ∨ k=2 → ∀ θ, |mode x k θ| ≤ 2*d) :
    |available κ x - 1| ≤ d := by
  have hp (k : ℝ) (hh : k=1 ∨ k=2) : power x k ≤ 8*d^2 := by
    have H (θ : ℝ) : mode x k θ ^ 2 ≤ (2*d)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu hh _) _
    rw [power]; linarith [H 0,H (-(π/2))]
  have hl (k : ℝ) : 0 ≤ power x k := by unfold power; positivity
  have hc : |contrast x| ≤ d := by
    rw [abs_le,contrast]
    constructor <;> nlinarith [hp 1 (Or.inl rfl),hp 2 (Or.inr rfl),hl 1,hl 2]
  rw [available,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hk.abs_le])).trans hc

lemma near_root {x : ℝ} (hx : 0 ≤ x) : |√x - 1| ≤ |x - 1| := by
  rw [show x-1=(√x-1)*(√x+1) by nlinarith [sq_sqrt hx],abs_mul]
  apply le_mul_of_one_le_right (abs_nonneg _)
  exact (le_add_of_nonneg_left (sqrt_nonneg _)).trans (le_abs_self _)

omit [NeZero n] in
lemma margin_small (hk : Small κ) (hd : 0 ≤ d) (hd' : d ≤ 1/100) (p : Gas n)
    (hm : |avg p.2| ≤ d) (hs : |second p.2 - 1| ≤ d)
    (hu : ∀ {k : ℝ}, k=1 ∨ k=2 → ∀ θ, |mode (lift p.1) k θ| ≤ 2*d) :
    margin κ p ≤ 20*d := by
  have ha := available_near hk hd hd' hu
  have he : |spread p.2 - 1| ≤ 2*d := by
    rw [spread,abs_le]
    constructor <;> nlinarith [(abs_le.mp hs).1,(abs_le.mp hs).2,
      pow_le_pow_left₀ (abs_nonneg _) hm 2,sq_abs (avg p.2)]
  have he' : 0 ≤ spread p.2 := by linarith [(abs_le.mp he).1]
  have h₁ := (near_root (x := available κ (lift p.1)) (by linarith [(abs_le.mp ha).1])).trans ha
  have h₂ := (near_root he').trans he
  have h₃ : 1/2 ≤ √(spread p.2) := by linarith [(abs_le.mp h₂).1]
  have hr : |ratio κ p - 1| ≤ 6*d := by
    have hp : 0 < √(spread p.2) := by linarith
    rw [ratio,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
    apply (abs_sub_le _ 1 _).trans
    rw [abs_sub_comm 1]
    nlinarith
  rw [margin]
  have hh : spread p.2 + 1 ≤ 3 := by linarith [(abs_le.mp he).2]
  linarith [mul_le_mul hr hh (by linarith) (by linarith)]


omit [NeZero n] in
lemma quota_radius (hr : 100000 ≤ r) (hn : (n:ℝ)=r^80) (hr' : r=(n:ℝ)^(1/80:ℝ)) :
    21*slack r + π/n < (n:ℝ)^(-(1/4:ℝ)) := by
  have hh : 0 < r := by linarith
  have h : π/n ≤ 4/r^21 := by
    rw [hn]
    exact div_le_div₀ (by norm_num) Real.pi_lt_four.le (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ r) (by decide : 21 ≤ 80))
  have hr₂ : (n:ℝ)^(1/4:ℝ) = r^20 := by
    rw [hr',← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  rw [Real.rpow_neg (Nat.cast_nonneg _),hr₂]
  apply lt_of_le_of_lt (add_le_add le_rfl h)
  rw [slack]
  field_simp
  linarith

lemma Tags.corrected_close (hr : 100000 ≤ r) (hM : moment₁₀ ≤ r) (hn : (n:ℝ)=r^80)
    (hr' : r=(n:ℝ)^(1/80:ℝ)) (hk : Small κ)
    (he : |ε| ≤ 1) (ht : 4 ≤ T) (hT : log (n:ℝ) / 4 ≤ T)
    (L : Tags (freeLaw ε T) n r) {z : Fin n → Particle} (hz : z ∈ L.good) :
    wasserstein (freeLaw ε T) (corrected κ (assemble z)) + π/n < (n:ℝ)^(-(1/4:ℝ)) := by
  haveI := freeLaw_prob he T
  have hh : 10 ≤ r := by linarith
  have hp : 0 < r := by linarith
  have hd : 0 ≤ slack r := by unfold slack; positivity
  have hd' : slack r ≤ 1/100 := by
    rw [slack,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [pow_le_pow_right₀ (by linarith : 1 ≤ r) (by decide : 1 ≤ 21)]
  have hw := L.transport hh hM hn he hz
  have hm := L.moments hh hM hn he hz
  have hu := margin_small hk hd hd' (assemble z) hm.1 hm.2
    (fun {_} => L.coefficients hh hM hn he ht hT hz)
  have hg := (wasserstein_tri (freeLaw_moment he T) (corrected κ (assemble z)) (assemble z)).trans
    (add_le_add ((gap_corrected _ _).trans hu) hw)
  linarith [quota_radius hr hn hr']

end Gases.RingGas.Maxwell
