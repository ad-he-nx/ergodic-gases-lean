module

public import Gases.MarkedEstimates

@[expose] public section
/-! Regularity of a typical marked schedule. We count visits using
the marker, apply differential comparison on their good intervals,
and use monotonicity between marked times. -/
noncomputable section
namespace Gases.Marked
open Set Real Filter Topology MeasureTheory Surface Returns
open BG (Field interval_gain shifted_field)

variable {h : ℝ} {k u J D : ℝ → ℝ}

/-- The good intervals start one or more units apart. The estimates on
them multiply across arbitrary intervening cap excursions. -/
theorem counted_gain {X : Type*} {T : X → X} {U : Set X} {x : X}
    (hh : 0 < h) (h1 : h ≤ 1) (hj : ∀ s, Field k J D s)
    (bd : ∀ s, u s < 0 → k s ≤ u s) (hk : u 0 < 0)
    (mono : Ordered u J D)
    (good : ∀ j : ℕ, T^[j] x ∈ U → ∀ s ∈ Icc (j : ℝ) (j+h), u s ≤ -h)
    {r : ℝ} (hr : |r| ≤ 2*h) (n : ℕ) {b : ℝ} (nb : (n : ℝ) ≤ b) (hb : u b < 0) :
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
      have hno : -h < 0 := neg_neg_of_pos hh
      have step := interval_gain (le_add_of_nonneg_right hh.le) hh h1 hj
        (fun s hs => (bd _ ((ga s hs).trans_lt hno)).trans (ga s hs)) hr
      rw [add_sub_cancel_left] at step
      exact (mul_le_mul_of_nonneg_left (ih le_rfl (ha.trans_lt hno)) (exp_pos _).le).trans
        (step.trans (mono _ b (by linarith) (he.trans_lt hno) hb))
    · rw [indicator_of_notMem hn,add_zero]
      exact ih (by linarith) hb

/-- Uniform in the initial Jacobi data, for both signs of the exponent. -/
def Rates (k u : ℝ → ℝ) (c : ℝ) :=
  ∀ J D : ℝ → ℝ, (∀ s, Field k J D s) →
    ∀ b : ℝ, 2 ≤ b → u b < 0 →
    exp (c*b) * (J 0*D 0) ≤ J b*D b ∧ exp (-(c*b)) * (J 0*D 0) ≤ J b*D b

theorem rates_of_visits {X : Type*} {T : X → X} {U : Set X} {x : X} {d : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hd : 0 < d)
    (bd : ∀ s, u s < 0 → k s ≤ u s) (hk : u 0 < 0)
    (ord : ∀ J D : ℝ → ℝ, (∀ s, Field k J D s) → Ordered u J D)
    (good : ∀ j : ℕ, T^[j] x ∈ U → ∀ s ∈ Icc (j : ℝ) (j+h), u s ≤ -h)
    (freq : ∀ n : ℕ, d * n ≤ Returns.visits T U x n) : Rates k u (h*h*d) := by
  intro J D hj b hb kb
  have mono := ord J D hj
  let n := ⌊b⌋₊
  have nb : (n : ℝ) ≤ b := Nat.floor_le (by linarith)
  have vn : d*b/2 ≤ Returns.visits T U x n := by
    apply le_trans _ (freq n)
    have H : b < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith
  have aux (r : ℝ) (hr : |r| ≤ h*h*d*b) : exp r * (J 0 * D 0) ≤ J b * D b := by
    rcases le_total 0 (J 0*D 0) with hp|hm
    · refine le_trans ?_ (counted_gain hh h1 hj bd hk mono good
        (r := 2*h) (by rw [abs_of_pos (by positivity)]) n nb kb)
      apply mul_le_mul_of_nonneg_right _ hp
      apply exp_le_exp.mpr
      linarith [(abs_le.mp hr).2,mul_le_mul_of_nonneg_left vn (sq_nonneg h)]
    · refine le_trans ?_ (counted_gain hh h1 hj bd hk mono good
        (r := -(2*h)) (by rw [abs_neg,abs_of_pos (by positivity)]) n nb kb)
      apply mul_le_mul_of_nonpos_right _ hm
      apply exp_le_exp.mpr
      linarith [(abs_le.mp hr).1,mul_le_mul_of_nonneg_left vn (sq_nonneg h)]
  have : 0 ≤ b := by linarith
  have he := abs_of_nonneg (show 0 ≤ h*h*d*b from by
    positivity)
  exact ⟨aux _ he.le,aux _ (by rw [abs_neg,he])⟩

lemma rates_shift {c a b : ℝ} (h : Rates (fun r => k (a+r)) (fun r => u (a+r)) c)
    (f : ∀ s, Field k J D s) (hb : a+2 ≤ b) (hi : u b < 0) :
    exp (c*(b-a)) * (J a*D a) ≤ J b*D b ∧ exp (-(c*(b-a))) * (J a*D a) ≤ J b*D b := by
  have H := h _ _ (shifted_field f a) (b-a) (by linarith) (by simpa only [add_sub_cancel] using! hi)
  simpa only [add_zero,add_sub_cancel] using! H

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {Φ : ℝ → X → X}
    {K U : X → ℝ} {σ : ℝ}

theorem regular_schedule (act : TorusAction Φ) (pres : MeasurePreserving (Φ σ) μ μ)
    (hc : Continuous U) (bd : ∀ x, U x < 0 → K x ≤ U x)
    (mon : ∀ x (J D : ℝ → ℝ), (∀ s, Field (fun r => K (Φ (σ*r) x)) J D s) →
      Ordered (fun r => U (Φ (σ*r) x)) J D) :
    ∀ᵐ x ∂μ, U x < 0 →
      ∃ h c S, Regular (fun r => K (Φ (σ*r) x)) (fun r => U (Φ (σ*r) x)) h c S := by
  have f (i : ℕ) := repeated pres (window_closed act hc σ (width i)).measurableSet
  filter_upwards [ae_all_iff.mpr f] with x hx ho
  obtain ⟨i,hi⟩ := in_window act hc ho σ
  obtain ⟨l,hl,hr⟩ := hx i hi
  let S := fun j : ℕ => (Φ σ)^[j] x ∈ block (Φ σ) (window Φ U σ (width i)) l
  have p := width_pos i
  have s := width_le i
  have v := width_pos l
  refine ⟨width i,width i*width i*width l,S,p,s,by positivity,hl,hr,?_,fun _ => bd _,?_⟩
  · intro j hj
    exact slide act hj.1
  intro j hj J D eq b hb hi'
  let y := (Φ σ)^[j] x
  have kk : U (Φ (σ*0) y) < 0 :=
    (hj.1 0 (left_mem_Icc.mpr p.le)).trans_lt (neg_neg_of_pos p)
  have rt : Rates (fun r => K (Φ (σ*r) y)) (fun r => U (Φ (σ*r) y)) (width i * width i * width l) :=
    rates_of_visits p s v (fun _ => bd _) kk (mon y) (fun _ h => slide act h) hj.2
  have E (W : X → ℝ) : (fun r => W (Φ (σ*r) y)) = fun r => W (Φ (σ*(j+r)) x) := by
    funext r
    simp only [y,step_iterate act,act.action,mul_add,add_comm]
  rw [E K,E U] at rt
  exact rates_shift (k := fun r => K (Φ (σ*r) x)) (u := fun r => U (Φ (σ*r) x))
    rt eq hb hi'

end Gases.Marked
