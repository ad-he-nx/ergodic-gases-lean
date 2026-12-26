module

public import Gases.New.MaxwellDyadicExtrapolation

@[expose] public section
/-! On free trajectories each Fourier mode is an N-term exponential
sum. A decaying envelope on the last N+1 samples improves the bound
at the first sample by a factor at most 1/4. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Turan
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology

variable {n : ℕ}

def tone (x : Vec n) (k : ℝ) :=
  (((n:ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, Complex.exp (((k*x i : ℝ):ℂ)*Complex.I)

lemma projection (x : Vec n) (k θ : ℝ) :
    mode x k θ = (tone x k * Complex.exp ((θ:ℂ)*Complex.I)).re := by
  rw [tone,mul_assoc,Finset.sum_mul]
  simp only [← Complex.exp_add,←add_mul,←Complex.ofReal_add]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  simp only [Complex.exp_ofReal_mul_I_re,mode]

lemma mode_le (x : Vec n) (k θ : ℝ) : |mode x k θ| ≤ ‖tone x k‖ := by
  rw [projection]
  apply (Complex.abs_re_le_norm _).trans_eq
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

lemma tone_le {x : Vec n} {k a : ℝ} (h : ∀ θ, |mode x k θ| ≤ a) : ‖tone x k‖ ≤ a := by
  let z := tone x k
  have he : z * Complex.exp (((-z.arg : ℝ) : ℂ) * Complex.I) = (‖z‖ : ℂ) := by
    conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc,←Complex.exp_add,←add_mul,Complex.ofReal_neg,add_neg_cancel,zero_mul,
      Complex.exp_zero,mul_one]
  have hh := h (-z.arg)
  rwa [projection,he,Complex.ofReal_re,abs_of_nonneg (norm_nonneg _)] at hh

def root (z : State n) (k : ℝ) (i : Fin n) :=
  Complex.exp (((k*10*z.2 i : ℝ):ℂ)*Complex.I)
def amplitude (z : State n) (k t : ℝ) (i : Fin n) :=
  (((n:ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (((k*(z.1 i + t*z.2 i) : ℝ):ℂ)*Complex.I)

lemma wave_eq (z : State n) (k t : ℝ) (j : ℕ) :
    wave (root z k) Finset.univ (amplitude z k t) j =
      tone (free z (t + 10*j)).1 k := by
  rw [wave,tone,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [amplitude,root,← Complex.exp_nat_mul,mul_assoc,← Complex.exp_add]
  simp only [free,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  congr 2
  push_cast
  ring

lemma factor [NeZero n] : 4^n * 2^n * exp ((n:ℝ)*(-5)) ≤ (1:ℝ)/4 := by
  have he : 32 ≤ exp 5 := by
    rw [show (5:ℝ) = (5:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (32:ℝ) ≤ 2^5)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1] : 2 ≤ exp 1) _)
  have hh : 4*2*exp (-5) ≤ (1:ℝ)/4 := by
    rw [exp_neg,mul_inv_le_iff₀ (exp_pos _)]
    linarith
  rw [Real.exp_nat_mul,←mul_pow,←mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hh _).trans
    (pow_le_of_le_one (by norm_num) (by norm_num) (NeZero.ne _))

lemma free_shrink [NeZero n] (z : State n) (k : ℝ) {B T t : ℝ} (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hT : t+20*n ≤ T)
    (h : ∀ u ∈ Icc 0 T, ∀ θ, |mode (free z u).1 k θ| ≤ B * exp (-u/2)) :
    ∀ θ, |mode (free z t).1 k θ| ≤ (1/4)*B*exp (-t/2) := by
  let E := B * exp (-t/2) * exp ((n:ℝ)*(-5))
  have hs : ∀ j ∈ Icc n (n+(Finset.univ : Finset (Fin n)).card),
      ‖wave (root z k) Finset.univ (amplitude z k t) j‖ ≤ E := by
    intro j hj
    have hu : (n:ℝ) ≤ j := by exact_mod_cast hj.1
    have hv : (j:ℝ) ≤ n+n := by
      have hh := hj.2
      simp only [Finset.card_univ,Fintype.card_fin] at hh
      exact_mod_cast hh
    rw [wave_eq]
    apply (tone_le (h _ ⟨by positivity,by linarith⟩)).trans
    rw [show E = B * exp (-t/2 + n*(-5)) by rw [Real.exp_add];unfold E;ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hB
  have he := extrapolate (root z k) Finset.univ
    (fun i => Complex.norm_exp_ofReal_mul_I _) (amplitude z k t)
    (by unfold E;positivity : 0 ≤ E) n hs
  rw [wave_eq,Nat.cast_zero,mul_zero,add_zero,Finset.card_univ,Fintype.card_fin] at he
  intro θ
  apply ((mode_le _ _ _).trans he).trans
  unfold E
  linarith [mul_le_mul_of_nonneg_right (factor (n:=n))
    (by positivity : 0 ≤ B*exp (-t/2))]

end Gases.RingGas.Maxwell.Turan
