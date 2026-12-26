module

public import Gases.Lyapunov

@[expose] public section
/-! Estimates in the normal plane at the beginnings of good blocks.
The stable and complementary components are controlled using the gap
between their two quadratic cones. -/
noncomputable section
namespace Gases.BG
open Set Real

variable {k J D L E : ℝ → ℝ} {S : ℕ → Prop} {h c C : ℝ}

def cost (C h : ℝ) := h*h*exp (-C*h)
lemma cost_pos (C : ℝ) (hh : 0 < h) : 0 < cost C h := by unfold cost; positivity

def Below (k J D : ℝ → ℝ) :=
  ∀ s, 0 ≤ s → k s ≤ 0 → J s * D s ≤ 0
def Above (k J D : ℝ → ℝ) :=
  ∀ s, 0 ≤ s → k s ≤ 0 → 0 ≤ J s * D s

lemma Regular.neg (r : Regular k h c S) {j : ℕ} (hj : S j) : k j ≤ 0 :=
  (r.good j hj j (left_mem_Icc.mpr (le_add_of_nonneg_right r.pos.le))).trans
    (neg_nonpos.mpr r.pos.le)

lemma Regular.edge (r : Regular k h c S) {j : ℕ} (hj : S j) : k (j+h) ≤ 0 :=
  (r.good j hj _ (right_mem_Icc.mpr (le_add_of_nonneg_right r.pos.le))).trans
    (neg_nonpos.mpr r.pos.le)

lemma Regular.inc (r : Regular k h c S) (bd : ∀ s, |1-k s| ≤ C)
    (eq : ∀ s, Field k J D s) {j : ℕ} (hj : S j) :
    cost C h * sqNorm J D j ≤ J (j+h)*D (j+h) - J j*D j := by
  have H := pulse (lt_add_of_pos_right (j : ℝ) r.pos) r.pos r.small eq (r.good _ hj) bd
  rwa [add_sub_cancel_left] at H

lemma Regular.angle (r : Regular k h c S) (bd : ∀ s, |1-k s| ≤ C)
    (eq : ∀ s, Field k J D s) (neg : Below k J D) {j : ℕ} (hj : S j) :
    cost C h * sqNorm J D j ≤ -(J j*D j) := by
  have := r.pos
  linarith [r.inc bd eq hj,neg (j+h) (by positivity) (r.edge hj)]

lemma split_angle {a b d e A : ℝ} (ha : 0 < A) (hn : A * (a^2+b^2) ≤ -(a*b))
    (hp : 0 ≤ d*e) :
    (a^2+b^2) + (d^2+e^2) ≤ (3 * ((1+A)/A^2) + 2) * ((a+d)^2 + (b+e)^2) := by
  have H : A^2 * (a^2+b^2) ≤ (1+A) * ((a+d)^2+(b+e)^2) := by
    linarith only [mul_le_mul_of_nonneg_left hn ha.le,mul_nonneg ha.le hp,
      sq_nonneg (A*a+(b+e)),sq_nonneg (A*b+(a+d)),mul_nonneg ha.le (sq_nonneg (a+d-(b+e)))]
  have HH : a^2+b^2 ≤ (1+A)/A^2 * ((a+d)^2+(b+e)^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  linarith [sq_nonneg (2*a+d),sq_nonneg (2*b+e)]

def splitCost (C h : ℝ) := 3 * ((1+cost C h)/(cost C h)^2) + 2

lemma splitCost_pos (C : ℝ) (hh : 0 < h) : 0 < splitCost C h := by
  have := cost_pos C hh
  unfold splitCost
  positivity

lemma Regular.split (r : Regular k h c S) (bd : ∀ s, |1-k s| ≤ C)
    (eq : ∀ s, Field k J D s) (neg : Below k J D) (pos : Above k L E)
    {j : ℕ} (hj : S j) :
    sqNorm J D j + sqNorm L E j ≤ splitCost C h * sqNorm (J+L) (D+E) j :=
  split_angle (cost_pos C r.pos) (r.angle bd eq neg hj) (pos j (by positivity) (r.neg hj))

def Ordered (k J D : ℝ → ℝ) :=
  ∀ a b, a ≤ b → k a ≤ 0 → k b ≤ 0 → J a*D a ≤ J b*D b

lemma Regular.forward (r : Regular k h c S) (bd : ∀ s, |1-k s| ≤ C)
    (eq : ∀ s, Field k J D s) (neg : Below k J D) (mon : Ordered k J D)
    {j l : ℕ} (hj : S j) (hl : S l) (jl : j ≤ l) :
    sqNorm J D l ≤ exp (2*c) / cost C h * exp (-(c*((l:ℝ)-j))) * sqNorm J D j := by
  have H := r.angle bd eq neg hl
  have N : -(J j*D j) ≤ sqNorm J D j := by
    unfold sqNorm
    nlinarith [sq_nonneg (J j+D j)]
  have G : -(J l*D l) ≤ exp (2*c) * exp (-(c*((l:ℝ)-j))) * sqNorm J D j := by
    by_cases h : (j:ℝ)+2 ≤ l
    · have h' := (r.gains j hj J D eq l h (r.neg hl)).2
      have c0 := r.rate
      have A : 1 ≤ exp (2*c) := one_le_exp_iff.mpr (by positivity)
      rw [mul_assoc]
      refine le_trans (b := exp (-(c*((l:ℝ)-j))) * sqNorm J D j) ?_
        (le_mul_of_one_le_left (by unfold sqNorm; positivity) A)
      linarith [mul_le_mul_of_nonneg_left N (exp_pos (-(c*((l:ℝ)-j)))).le]
    · have M := mon j l (by exact_mod_cast jl) (r.neg hj) (r.neg hl)
      apply le_trans (show -(J l*D l) ≤ sqNorm J D j by linarith)
      rw [← exp_add]
      exact le_mul_of_one_le_left (by unfold sqNorm; positivity)
        (one_le_exp_iff.mpr (by nlinarith [r.rate]))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (cost_pos C r.pos)]
  linarith

lemma Regular.backward (r : Regular k h c S) (bd : ∀ s, |1-k s| ≤ C)
    (eq : ∀ s, Field k J D s) (pos : Above k J D) (mon : Ordered k J D)
    {j l : ℕ} (hj : S j) (hl : S l) (lj : l ≤ j) :
    sqNorm J D l ≤ (1 + 1 / cost C h) * sqNorm J D j := by
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  have hj0 : 0 ≤ sqNorm J D j := by unfold sqNorm; positivity
  have hC := cost_pos C r.pos
  rcases lj.eq_or_lt with rfl|lj
  · exact le_add_of_nonneg_right (by positivity)
  have he : (l:ℝ)+h ≤ j := le_trans (add_le_add_right r.small _) (by exact_mod_cast lj)
  have H := mon (l+h) j he (r.edge hl) (r.neg hj)
  have N : J j*D j ≤ sqNorm J D j := by
    unfold sqNorm
    nlinarith [sq_nonneg (J j-D j)]
  refine le_trans ?_ (le_add_of_nonneg_left hj0)
  rw [le_div_iff₀ hC]
  linarith [r.inc bd eq hl,pos l (by positivity) (r.neg hl)]

end Gases.BG
