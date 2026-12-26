module

public import Gases.New.MaxwellLimit
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

@[expose] public section
/-! Quantitative Poisson summation for the modulated Maxwellian on a velocity grid. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {h : ℝ}

def bell (x : ℝ) := exp (-x^2/2)
def pref := (√(2*π))⁻¹
def gauss (x : ℝ) := pref * bell x

lemma gauss_eq : gauss = gaussianPDFReal 0 1 := by
  ext x
  simp [gauss,pref,bell,gaussianPDFReal]

lemma pref_pos : 0 < pref := by unfold pref; positivity
lemma gauss_pos (x : ℝ) : 0 < gauss x := mul_pos pref_pos (exp_pos _)
lemma pref_le : pref ≤ 1 := by
  unfold pref
  exact inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three])

def envelope (h : ℝ) (j : ℤ) := exp (-h * |(j:ℝ)|)

lemma env_sum (hh : 0 < h) :
    Summable (envelope h) ∧ h * (∑' j, envelope h j) ≤ h + 2 := by
  have hn := (exp_pos (-h)).le
  have hl := exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have he (n : ℕ) : envelope h n = (exp (-h))^n := by
    simp [envelope,← exp_nat_mul,mul_comm]
  have he' (n : ℕ) : envelope h (-(n+1)) = (exp (-h))^(n+1) := by
    convert! he (n+1) using 1
    simp only [envelope,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_add,Nat.cast_one,abs_neg]
  have hs := summable_geometric_of_lt_one hn hl
  constructor
  · rw [summable_int_iff_summable_nat_and_neg]
    simpa [he,envelope,← exp_nat_mul,mul_comm] using! And.intro hs hs
  rw [tsum_of_nat_of_neg_add_one (by simpa only [he] using! hs)
    (by simpa only [he'] using! (summable_nat_add_iff 1).mpr hs)]
  simp_rw [he,he']
  rw [eq_sub_of_add_eq' hs.tsum_eq_zero_add.symm,tsum_geometric_of_lt_one hn hl,pow_zero]
  have he₁ : h ≤ (1+h)*(1-exp (-h)) := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) hn
    rw [← exp_add,add_neg_cancel,exp_zero] at H
    linarith
  have H := (mul_inv_le_iff₀ (sub_pos.mpr hl)).mpr he₁
  linarith

def phasor (h t : ℝ) (j : ℤ) : ℂ :=
  Complex.exp (((-((j:ℝ)*h)^2/2:ℝ):ℂ) + ((t*((j:ℝ)*h):ℝ):ℂ)*Complex.I)

lemma phasor_sum (hh : 0 < h) (t : ℝ) : Summable (phasor h t) := by
  apply Summable.of_norm_bounded ((env_sum hh).1.mul_left (exp 1))
  intro j
  simp only [phasor,Complex.norm_exp,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,envelope,← exp_add,exp_le_exp]
  nlinarith [sq_nonneg (h*|(j:ℝ)|-1),show (h*|(j:ℝ)|)^2=h^2*(j:ℝ)^2 by
    rw [mul_pow,sq_abs]]

set_option maxHeartbeats 800000 in
lemma theta (hh : 0 < h) (t : ℝ) :
    (∑' j : ℤ, h * gauss (j*h) * cos (t*(j*h))) =
    ∑' j : ℤ, bell (2*π/h*j-t) := by
  let a := h^2/(2*π)
  let b := ((t*h/(2*π):ℝ):ℂ)*Complex.I
  have ha : 0 < a := by unfold a; positivity
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have lhs (j : ℤ) : Complex.exp (-π*(a:ℂ)*(j:ℂ)^2 + 2*π*b*j) = phasor h t j := by
    unfold phasor a b
    congr 1
    push_cast
    field_simp
  have rhs (j : ℤ) : Complex.exp (-π/(a:ℂ)*((j:ℂ)+Complex.I*b)^2) =
      (bell (2*π/h*j-t):ℂ) := by
    unfold a b bell
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rw [← mul_assoc,show Complex.I*((t:ℂ)*h/(2*π))*Complex.I =
      -((t:ℂ)*h/(2*π)) by rw [mul_comm Complex.I,mul_assoc,Complex.I_mul_I,mul_neg_one]]
    field_simp
    ring
  have root : (a:ℂ) ^ (1/2:ℂ) = ((h*pref:ℝ):ℂ) := by
    have q := Complex.ofReal_cpow ha.le (1/2)
    rw [← Real.sqrt_eq_rpow, show ((1/2:ℝ):ℂ) = 1/2 by norm_num] at q
    rw [← q]
    unfold a pref
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hh.le,div_eq_mul_inv]
  have H := Complex.tsum_exp_neg_quadratic (a := (a:ℂ)) (by simpa using! ha) b
  simp_rw [lhs,rhs] at H
  rw [root,← Complex.ofReal_tsum,← Complex.ofReal_one,← Complex.ofReal_div,
    ← Complex.ofReal_mul] at H
  have H' := congrArg Complex.re H
  rw [Complex.re_tsum (phasor_sum hh t),Complex.ofReal_re] at H'
  have key (j : ℤ) : h * gauss (j*h) * cos (t*(j*h)) = (h*pref)*(phasor h t j).re := by
    simp only [gauss,bell,phasor,Complex.exp_re,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
    ring
  simp_rw [key]
  rw [tsum_mul_left,H',← mul_assoc,mul_one_div_cancel (mul_pos hh pref_pos).ne',one_mul]


lemma env_approx (s : Finset ℤ) (f : ℤ → ℝ) (hh : 0 < h) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ j ∉ s, |f j| ≤ B * (h * envelope h j)) :
    |(∑' j, f j) - ∑ j ∈ s, f j| ≤ B * (h+2) := by
  let g : ℤ → ℝ := (s:Set ℤ).indicator f
  have hg : Summable g := summable_of_ne_finset_zero (s := s)
    (fun j hj => indicator_of_notMem hj f)
  have he (j : ℤ) : ‖f j - g j‖ ≤ B * (h * envelope h j) := by
    rw [Real.norm_eq_abs]
    by_cases hj : j ∈ s
    · rw [show g j = f j from indicator_of_mem hj f,sub_self,abs_zero]
      unfold envelope; positivity
    simpa [g,hj] using! hf j hj
  have hs := ((env_sum hh).1.mul_left h).mul_left B
  have hd := Summable.of_norm_bounded hs he
  have hc : ∑' j, g j = ∑ j ∈ s, f j := by
    rw [tsum_eq_sum (s := s) (fun j hj => show g j = 0 from indicator_of_notMem hj f)]
    exact Finset.sum_congr rfl fun j hj => indicator_of_mem hj f
  have hsum : Summable f := by simpa using! hd.add hg
  rw [← hc, ← hsum.tsum_sub hg,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hd.norm).trans ((hd.norm.tsum_le_tsum he hs).trans (by
    simp_rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (env_sum hh).2 hb))

end Gases.RingGas.Maxwell
