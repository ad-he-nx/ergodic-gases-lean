module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Lyapunov–Perron construction for a sequence of maps between copies
of a real Banach space. The forward and backward estimates are required
only on their indicated half ranges. The jump of the Green kernel is the
identity, which recovers the orbit equation after taking the sum. -/
noncomputable section
namespace Gases.Perron
open Real Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Bounds (η K L : ℝ) (F : ℕ → E → E) (A : ℕ → E →L[ℝ] E)
    (P Q : ℕ → ℕ → E →L[ℝ] E) : Prop where
  eta : 0 < η
  k : 0 < K
  l : 0 < L
  zero : ∀ n, F n 0 = 0
  rem : ∀ n v w, ‖(F n v - A n v) - (F n w - A n w)‖ ≤ L * max ‖v‖ ‖w‖ * ‖v-w‖
  split : ∀ n v, P n n v + Q n n v = v
  p : ∀ n m v, A n (P n m v) = P (n+1) m v
  q : ∀ n m v, A n (Q n m v) = Q (n+1) m v
  stable : ∀ n m : ℕ, m ≤ n → ∀ v, ‖P n m v‖ ≤ K * exp (η*m - 3*η*((n:ℝ)-m)) * ‖v‖
  other : ∀ n m : ℕ, n ≤ m → ∀ v, ‖Q n m v‖ ≤ K * exp (η*m) * ‖v‖

variable {η K L : ℝ} {F : ℕ → E → E} {A : ℕ → E →L[ℝ] E}
    {P Q : ℕ → ℕ → E →L[ℝ] E}

def kernel (P Q : ℕ → ℕ → E →L[ℝ] E) (n j : ℕ) : E →L[ℝ] E :=
  if j < n then P n (j+1) else - Q n (j+1)

def decay (η : ℝ) (n : ℕ) := exp (-2*η*n)

lemma decay_pos (η : ℝ) (n : ℕ) : 0 < decay η n := exp_pos _

def orbit (η : ℝ) (w : ℕ →ᵇ E) (n : ℕ) := decay η n • w n

def residual (F : ℕ → E → E) (A : ℕ → E →L[ℝ] E) (η : ℝ) (w : ℕ →ᵇ E) (j : ℕ) :=
  F j (orbit η w j) - A j (orbit η w j)

def term (F : ℕ → E → E) (A : ℕ → E →L[ℝ] E)
    (P Q : ℕ → ℕ → E →L[ℝ] E) (η : ℝ) (w : ℕ →ᵇ E) (n j : ℕ) :=
  kernel P Q n j (residual F A η w j)

def bound (η K L : ℝ) := K * exp (3*η) * L

def factor (η K L : ℝ) := bound η K L * (1-exp (-η))⁻¹

lemma orbit_norm (η : ℝ) (w : ℕ →ᵇ E) (j : ℕ) :
    ‖orbit η w j‖ ≤ decay η j * ‖w‖ := by
  rw [orbit,norm_smul,Real.norm_of_nonneg (decay_pos η j).le]
  exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm j) (decay_pos η j).le

lemma orbit_sub (η : ℝ) (w z : ℕ →ᵇ E) (j : ℕ) :
    orbit η w j - orbit η z j = orbit η (w-z) j := by
  simp only [orbit,BoundedContinuousFunction.sub_apply,smul_sub]

namespace Bounds
variable (h : Bounds η K L F A P Q)
include h

lemma rate_lt : exp (-η) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.eta)

lemma factor_pos : 0 < factor η K L :=
  mul_pos (mul_pos (mul_pos h.k (exp_pos _)) h.l)
    (inv_pos.mpr (sub_pos.mpr h.rate_lt))

lemma kernel_jump (n j : ℕ) (v : E) :
    kernel P Q (n+1) j v = A n (kernel P Q n j v) + (if j=n then v else 0) := by
  rcases lt_trichotomy j n with hj|rfl|hj
  · rw [kernel,if_pos (by omega : j < n+1),kernel,if_pos hj,h.p,if_neg hj.ne,add_zero]
  · simp only [kernel,if_pos (Nat.lt_succ_self j),if_neg (lt_irrefl j),
      ContinuousLinearMap.neg_apply,map_neg,h.q,ite_true]
    exact eq_neg_add_iff_add_eq.mpr (by rw [add_comm]; exact h.split _ _)
  · rw [kernel,if_neg (by omega : ¬ j < n+1),kernel,if_neg (not_lt.mpr hj.le),
      ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,map_neg,h.q,
      if_neg hj.ne',add_zero]

lemma initial (n : ℕ) (a : E) :
    ‖P n 0 a‖ ≤ decay η n * (K * ‖a‖) := by
  refine (h.stable n 0 (Nat.zero_le _) a).trans ?_
  rw [mul_left_comm (decay η n),← mul_assoc]
  have hp := mul_nonneg h.eta.le (Nat.cast_nonneg (α := ℝ) n)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by push_cast; linarith)) h.k.le)
    (norm_nonneg _)

lemma kernel_bound (n j : ℕ) (v : E) :
    ‖kernel P Q n j v‖ ≤ K * exp (3*η - 2*η*n + 3*η*j) * ‖v‖ := by
  by_cases a : j < n
  · rw [kernel,if_pos a]
    refine (h.stable n (j+1) a v).trans ?_
    have hj : (j:ℝ) + 1 ≤ n := by exact_mod_cast (show j+1 ≤ n from a)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        push_cast
        linarith [mul_nonneg h.eta.le (sub_nonneg.mpr hj)])) h.k.le) (norm_nonneg _)
  · rw [kernel,if_neg a,ContinuousLinearMap.neg_apply,norm_neg]
    refine (h.other n (j+1) (by omega) v).trans ?_
    have hj : (n:ℝ) ≤ j := by exact_mod_cast le_of_not_gt a
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        push_cast
        linarith [h.eta,mul_nonneg h.eta.le (sub_nonneg.mpr hj)])) h.k.le) (norm_nonneg _)

lemma residual_sub (w z : ℕ →ᵇ E) (j : ℕ) :
    ‖residual F A η w j - residual F A η z j‖ ≤
      L * (decay η j * max ‖w‖ ‖z‖) * (decay η j * ‖w-z‖) := by
  refine (h.rem j (orbit η w j) (orbit η z j)).trans ?_
  rw [orbit_sub]
  have hd := (decay_pos η j).le
  have hm : max ‖orbit η w j‖ ‖orbit η z j‖ ≤ decay η j * max ‖w‖ ‖z‖ :=
    max_le ((orbit_norm _ _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hd))
      ((orbit_norm _ _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hd))
  have hl := h.l
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm hl.le) (orbit_norm _ _ _) (norm_nonneg _)
    (by positivity)

lemma term_sub (w z : ℕ →ᵇ E) (n j : ℕ) :
    ‖term F A P Q η w n j - term F A P Q η z n j‖ ≤
      (decay η n * (bound η K L * max ‖w‖ ‖z‖ * ‖w-z‖)) * exp (-η)^j := by
  rw [term,term,← map_sub]
  refine (h.kernel_bound n j _).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.residual_sub w z j)
    (mul_pos h.k (exp_pos _)).le).trans_eq ?_
  have he : exp (3*η - 2*η*n + 3*η*j) * decay η j * decay η j =
      decay η n * exp (3*η) * exp (-η)^j := by
    unfold decay
    rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  unfold bound
  linear_combination K * L * max ‖w‖ ‖z‖ * ‖w-z‖ * he

lemma term_zero (n j : ℕ) : term F A P Q η 0 n j = 0 := by
  simp [term,residual,orbit,h.zero]

end Bounds
end Gases.Perron
