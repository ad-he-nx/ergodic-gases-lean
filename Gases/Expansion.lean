module

public import Gases.Recurrence

@[expose] public section
/-! Quantitative estimates for the transverse Jacobi equation.
Positive and negative exponential multipliers are both valid, even for
vectors outside the positive cone. -/
noncomputable section
namespace Gases.BG
open Set Real Filter Topology

variable {a b h C : ℝ} {k J D : ℝ → ℝ}

lemma comparison {f g : ℝ → ℝ} (ab : a ≤ b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc a b, C * f x ≤ g x) :
    exp (C*(b-a)) * f a ≤ f b := by
  rcases ab.eq_or_lt with rfl|ab
  · simp
  let L := fun x => exp (C*(b-x))
  have dl (x : ℝ) : HasDerivAt L (L x * (-C)) x := by
    simpa [L] using! (((hasDerivAt_const x b).sub (hasDerivAt_id' x)).const_mul C).exp
  obtain ⟨x,hx,H⟩ := slope ab (fun x hx => (dl x).fun_mul (df x hx))
  have hpos : 0 ≤ L x * (-C) * f x + L x * g x := by
    linarith only [show 0 ≤ L x * (g x - C * f x) from
        mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hg x (Ioo_subset_Icc_self hx)))]
  rw [H] at hpos
  have hh := (le_div_iff₀ (sub_pos.mpr ab)).mp hpos
  simpa only [L,sub_self,mul_zero,exp_zero,one_mul,zero_mul,sub_nonneg] using! hh

def sqNorm (J D : ℝ → ℝ) (s : ℝ) := J s ^ 2 + D s ^ 2

lemma d_sqNorm {s : ℝ} (eq : Field k J D s) :
    HasDerivAt (sqNorm J D) ((1-k s)*(2*J s*D s)) s := by
  unfold sqNorm
  convert! (eq.1.fun_pow 2).add (eq.2.fun_pow 2) using 1
  ring

lemma control_sqNorm {s : ℝ} (hk : |1-k s| ≤ C) :
    |(1-k s)*(2*J s*D s)| ≤ C * sqNorm J D s := by
  rw [abs_mul]
  have hi : |2*J s*D s| ≤ sqNorm J D s := by
    unfold sqNorm
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (J s + D s)],
      by nlinarith [sq_nonneg (J s - D s)]⟩
  exact mul_le_mul hk hi (abs_nonneg _) ((abs_nonneg _).trans hk)

lemma stretch (ab : a ≤ b) (hj : ∀ s, Field k J D s) (hk : ∀ s, |1-k s| ≤ C) :
    exp (-C*(b-a)) * sqNorm J D a ≤ sqNorm J D b ∧
    sqNorm J D b ≤ exp (C*(b-a)) * sqNorm J D a := by
  constructor
  · refine comparison ab (fun x _ => d_sqNorm (hj x)) ?_
    intro x _
    rw [neg_mul]
    exact (abs_le.mp (control_sqNorm (hk x))).1
  · have H := comparison (C := C) ab (fun x _ => (d_sqNorm (hj x)).neg) (by
      intro x _
      simp only [Pi.neg_apply,mul_neg,neg_le_neg_iff]
      exact (abs_le.mp (control_sqNorm (hk x))).2)
    simpa using! H

lemma interval_gain (ab : a ≤ b) (hh : 0 < h) (h1 : h ≤ 1) (hj : ∀ s, Field k J D s)
    (hk : ∀ s ∈ Icc a b, k s ≤ -h) {r : ℝ} (hr : |r| ≤ 2*h) :
    exp (r*(b-a)) * (J a*D a) ≤ J b*D b := by
  refine comparison ab (fun x _ => product_deriv (hj x)) ?_
  intro x hx
  calc
    _ ≤ |r| * |J x * D x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ (2*h) * |J x * D x| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
    _ ≤ h * (J x ^ 2 + D x ^ 2) := by
      rw [abs_mul]
      nlinarith [mul_nonneg hh.le (sq_nonneg (|J x| - |D x|)),sq_abs (J x),sq_abs (D x),
        congrArg (h * ·) (sq_abs (J x)),congrArg (h * ·) (sq_abs (D x))]
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right (hk x hx) (sq_nonneg (J x)),
        mul_le_mul_of_nonneg_right h1 (sq_nonneg (D x))]

lemma pulse (ab : a < b) (hh : 0 < h) (h1 : h ≤ 1) (hj : ∀ s, Field k J D s)
    (hk : ∀ s ∈ Icc a b, k s ≤ -h) (bound : ∀ s, |1-k s| ≤ C) :
    (b-a)*h*exp (-C*(b-a))*sqNorm J D a ≤ J b*D b - J a*D a := by
  obtain ⟨x,hx,H⟩ := slope ab (fun x _ => product_deriv (hj x))
  have hc := (abs_nonneg _).trans (bound x)
  have he : exp (-C*(b-a))*sqNorm J D a ≤ sqNorm J D x := by
    apply le_trans _ (stretch hx.1.le hj bound).1
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [hx.2]))
      (by unfold sqNorm; positivity)
  have hi : h * sqNorm J D x ≤ D x ^ 2 - k x * J x ^ 2 := by
    unfold sqNorm
    nlinarith [mul_le_mul_of_nonneg_right (hk x (Ioo_subset_Icc_self hx)) (sq_nonneg (J x)),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (D x))]
  have e := (le_div_iff₀ (sub_pos.mpr ab)).mp
    (((mul_le_mul_of_nonneg_left he hh.le).trans hi).trans_eq H)
  linarith


/-- The good intervals start one or more units apart. The estimates on
them multiply across arbitrary intervening cap excursions. -/
theorem counted_gain {X : Type*} {T : X → X} {U : Set X} {x : X}
    (hh : 0 < h) (h1 : h ≤ 1) (hj : ∀ s, Field k J D s)
    (hk : k 0 ≤ 0)
    (mono : ∀ a b, a ≤ b → k a ≤ 0 → k b ≤ 0 → J a * D a ≤ J b * D b)
    (good : ∀ j : ℕ, T^[j] x ∈ U → ∀ s ∈ Icc (j : ℝ) (j+h), k s ≤ -h)
    {r : ℝ} (hr : |r| ≤ 2*h) (n : ℕ) {b : ℝ} (nb : (n : ℝ) ≤ b) (hb : k b ≤ 0) :
    exp (r*h*Returns.visits T U x n) * (J 0*D 0) ≤ J b*D b := by
  induction n generalizing b with
  | zero =>
    simp only [Returns.visits,Finset.range_zero,Finset.sum_empty,mul_zero,exp_zero,one_mul]
    exact mono 0 b (by simpa using! nb) hk hb
  | succ n ih =>
    push_cast at nb
    rw [Returns.visits_succ]
    by_cases hn : T^[n] x ∈ U
    · rw [indicator_of_mem hn,Pi.one_apply,mul_add,mul_one,add_comm,exp_add,mul_assoc]
      have ga := good n hn
      have ha := ga n (left_mem_Icc.mpr (le_add_of_nonneg_right hh.le))
      have he := ga (n+h) (right_mem_Icc.mpr (le_add_of_nonneg_right hh.le))
      have hno : -h ≤ 0 := neg_nonpos.mpr hh.le
      have step := interval_gain (le_add_of_nonneg_right hh.le) hh h1 hj ga hr
      rw [add_sub_cancel_left] at step
      exact (mul_le_mul_of_nonneg_left (ih le_rfl (ha.trans hno)) (exp_pos _).le).trans
        (step.trans (mono _ b (by linarith) (he.trans hno) hb))
    · rw [indicator_of_notMem hn,add_zero]
      exact ih (by linarith) hb

/-- Uniform in the initial Jacobi data, for both signs of the exponent. -/
def Rates (k : ℝ → ℝ) (c : ℝ) :=
  ∀ J D : ℝ → ℝ, (∀ s, Field k J D s) →
    ∀ b : ℝ, 2 ≤ b → k b ≤ 0 →
    exp (c*b) * (J 0*D 0) ≤ J b*D b ∧ exp (-(c*b)) * (J 0*D 0) ≤ J b*D b

theorem rates_of_visits {X : Type*} {T : X → X} {U : Set X} {x : X} {d : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hd : 0 < d)
    (hk : k 0 ≤ 0) (co : Continuous k) (cap : ∀ a b, CapSegments k a b)
    (good : ∀ j : ℕ, T^[j] x ∈ U → ∀ s ∈ Icc (j : ℝ) (j+h), k s ≤ -h)
    (freq : ∀ n : ℕ, d * n ≤ Returns.visits T U x n) : Rates k (h*h*d) := by
  intro J D hj b hb kb
  have mono : ∀ a b, a ≤ b → k a ≤ 0 → k b ≤ 0 → J a * D a ≤ J b * D b := by
    intro a b ab ha hb
    rcases ab.eq_or_lt with rfl|ab
    · exact le_rfl
    exact cone_nondecreasing ab co ha hb (cap _ _) (fun s _ => hj s)
  let n := ⌊b⌋₊
  have nb : (n : ℝ) ≤ b := Nat.floor_le (by linarith)
  have vn : d*b/2 ≤ Returns.visits T U x n := by
    apply le_trans _ (freq n)
    have H : b < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith
  have aux (r : ℝ) (hr : |r| ≤ h*h*d*b) : exp r * (J 0 * D 0) ≤ J b * D b := by
    rcases le_total 0 (J 0*D 0) with hp|hm
    · refine le_trans ?_ (counted_gain hh h1 hj hk mono good
        (r := 2*h) (by rw [abs_of_pos (by positivity)]) n nb kb)
      apply mul_le_mul_of_nonneg_right _ hp
      apply exp_le_exp.mpr
      linarith [(abs_le.mp hr).2,mul_le_mul_of_nonneg_left vn (sq_nonneg h)]
    · refine le_trans ?_ (counted_gain hh h1 hj hk mono good
        (r := -(2*h)) (by rw [abs_neg,abs_of_pos (by positivity)]) n nb kb)
      apply mul_le_mul_of_nonpos_right _ hm
      apply exp_le_exp.mpr
      linarith [(abs_le.mp hr).1,mul_le_mul_of_nonneg_left vn (sq_nonneg h)]
  have : 0 ≤ b := by linarith
  have he := abs_of_nonneg (show 0 ≤ h*h*d*b from by
    positivity)
  exact ⟨aux _ he.le,aux _ (by rw [abs_neg,he])⟩

end Gases.BG
