module

public import Gases.MarkedDefs

@[expose] public section
/-! Block estimates for the actual Jacobi equation on marked schedules. -/
noncomputable section
namespace Gases.Marked
open Set Real
open BG (Field sqNorm cost cost_pos splitCost splitCost_pos pulse split_angle
  select_times sum_field sqNorm_pos enlarge bridge_times)

variable {k u J D L E : ℝ → ℝ} {S : ℕ → Prop} {h c C : ℝ}

lemma Regular.curvature (r : Regular k u h c S) {j : ℕ} (hj : S j) :
    ∀ s ∈ Icc (j : ℝ) (j+h), k s ≤ -h := by
  intro s hs
  have H := r.good j hj s hs
  exact (r.bound _ (H.trans_lt (neg_neg_of_pos r.pos))).trans H

lemma Regular.neg (r : Regular k u h c S) {j : ℕ} (hj : S j) : u j < 0 :=
  (r.good j hj j (left_mem_Icc.mpr (le_add_of_nonneg_right r.pos.le))).trans_lt
    (neg_neg_of_pos r.pos)

lemma Regular.edge (r : Regular k u h c S) {j : ℕ} (hj : S j) : u (j+h) < 0 :=
  (r.good j hj _ (right_mem_Icc.mpr (le_add_of_nonneg_right r.pos.le))).trans_lt
    (neg_neg_of_pos r.pos)

lemma Regular.inc (r : Regular k u h c S) (bd : ∀ s, |1-k s| ≤ C)
    (eq : ∀ s, Field k J D s) {j : ℕ} (hj : S j) :
    cost C h * sqNorm J D j ≤ J (j+h)*D (j+h) - J j*D j := by
  have H := pulse (lt_add_of_pos_right (j : ℝ) r.pos) r.pos r.small eq (r.curvature hj) bd
  rwa [add_sub_cancel_left] at H

lemma Regular.angle (r : Regular k u h c S) (bd : ∀ s, |1-k s| ≤ C)
    (eq : ∀ s, Field k J D s) (neg : Below u J D) {j : ℕ} (hj : S j) :
    cost C h * sqNorm J D j ≤ -(J j*D j) := by
  have := r.pos
  linarith [r.inc bd eq hj,neg (j+h) (by positivity) (r.edge hj)]

lemma Regular.split (r : Regular k u h c S) (bd : ∀ s, |1-k s| ≤ C)
    (eq : ∀ s, Field k J D s) (neg : Below u J D) (pos : Above u L E)
    {j : ℕ} (hj : S j) :
    sqNorm J D j + sqNorm L E j ≤ splitCost C h * sqNorm (J+L) (D+E) j :=
  split_angle (cost_pos C r.pos) (r.angle bd eq neg hj) (pos j (by positivity) (r.neg hj))

lemma Regular.forward (r : Regular k u h c S) (bd : ∀ s, |1-k s| ≤ C)
    (eq : ∀ s, Field k J D s) (neg : Below u J D) (mon : Ordered u J D)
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

lemma Regular.backward (r : Regular k u h c S) (bd : ∀ s, |1-k s| ≤ C)
    (eq : ∀ s, Field k J D s) (pos : Above u J D) (mon : Ordered u J D)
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

theorem Regular.estimates (r : Regular k u h c S) (hC : 0 < C) (bd : ∀ s, |1-k s| ≤ C) :
    ∃ K : ℝ, 0 < K ∧ Estimates k u (c/12) K := by
  obtain ⟨B,hB,H⟩ := select_times r.dense r.rate hC
  let A := exp (2*c) / cost C h
  let R := 1 + 1 / cost C h
  have hc := cost_pos C r.pos
  have hs := splitCost_pos C r.pos
  have ha : 0 < A := by unfold A; positivity
  have hr : 0 < R := by unfold R; positivity
  let M := (A+R)*splitCost C h
  refine ⟨M*exp B,by unfold M; positivity,?_⟩
  intro J D L E eq eq' neg pos mon mon'
  have sum := sum_field eq eq'
  constructor
  · intro n m mn
    obtain ⟨j,l,sj,sl,jm,ln,jl,rate,_⟩ := H m n mn
    have step : sqNorm J D l ≤ (A * splitCost C h) * exp (-(c*((l:ℝ)-j))) *
        sqNorm (J+L) (D+E) j := by
      have hh := (le_add_of_nonneg_right (sqNorm_pos L E j) : sqNorm J D j ≤ _).trans
        (r.split bd eq neg pos sj)
      apply (r.forward bd eq neg mon sj sl jl).trans
      rw [show A*splitCost C h*exp (-(c*((l:ℝ)-j)))*sqNorm (J+L) (D+E) j =
          A*exp (-(c*((l:ℝ)-j)))*(splitCost C h * sqNorm (J+L) (D+E) j) by ring]
      exact mul_le_mul_of_nonneg_left hh (mul_pos ha (exp_pos _)).le
    rw [mul_assoc M,← exp_add]
    exact enlarge (sqNorm_pos _ _ _) (mul_pos ha hs)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr.le) hs.le)
      (by rw [← sub_eq_add_neg]; exact rate)
      (bridge_times (mul_pos ha hs) jm ln bd eq sum step)
  · intro n m nm
    obtain ⟨l,j,sl,sj,ln,jm,lj,_,rate⟩ := H n m nm
    have step : sqNorm L E l ≤ (R * splitCost C h) * exp 0 * sqNorm (J+L) (D+E) j := by
      have hh := (le_add_of_nonneg_left (sqNorm_pos J D j) : sqNorm L E j ≤ _).trans
        (r.split bd eq neg pos sj)
      rw [exp_zero,mul_one,mul_assoc]
      exact (r.backward bd eq' pos mon' sj sl lj).trans (mul_le_mul_of_nonneg_left hh hr.le)
    rw [mul_assoc M,← exp_add]
    exact enlarge (sqNorm_pos _ _ _) (mul_pos hr hs)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) hs.le)
      (by rw [add_zero]; exact rate)
      (bridge_times (mul_pos hr hs) jm ln bd eq' sum step)

lemma shrink_rate {h c c' : ℝ} {S : ℕ → Prop} {k u : ℝ → ℝ}
    (r : Regular k u h c S) (hc' : 0 < c') (le : c' ≤ c) :
    Regular k u h c' S := by
  refine ⟨r.pos,r.small,hc',r.start,r.dense,r.good,r.bound,?_⟩
  intro j hj J D eq b hb hi
  have H := r.gains j hj J D eq b hb hi
  have u := mul_le_mul_of_nonneg_right le (show 0 ≤ b-j by linarith)
  have v := mul_nonneg hc'.le (show 0 ≤ b-j by linarith)
  rcases le_total 0 (J j * D j) with pos|neg
  · exact ⟨(mul_le_mul_of_nonneg_right (exp_le_exp.mpr u) pos).trans H.1,
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith : -(c'*(b-j)) ≤ c*(b-j))) pos).trans H.1⟩
  · exact ⟨(mul_le_mul_of_nonpos_right (exp_le_exp.mpr
      (by linarith : -(c*(b-j)) ≤ c'*(b-j))) neg).trans H.2,
      (mul_le_mul_of_nonpos_right (exp_le_exp.mpr (neg_le_neg u)) neg).trans H.2⟩

end Gases.Marked
