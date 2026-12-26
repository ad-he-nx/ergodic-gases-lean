module

public import Gases.New.RingDamping

@[expose] public section
/-! Any actual trajectory with a two-mode envelope B exp(-t/2)
shadows its terminal free data backwards. This uses the force on the
actual trajectory and does not presume cancellation for free data. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Turan
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology

variable {n : ℕ} {κ B T : ℝ}

lemma reversed_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hz : f T = 0)
    (hb : ∀ t ∈ Icc 0 T, ‖f' t‖ ≤ C * exp (-t/2)) :
    ∀ t ∈ Icc 0 T, ‖f t‖ ≤ 2*C * exp (-t/2) := by
  let g (t : ℝ) := f (-t)
  have he (t : ℝ) : HasDerivAt g (-f' (-t)) t := by
    simpa only [g,Function.comp_def,neg_smul,one_smul] using! (hd (-t)).scomp t (hasDerivAt_id' t).neg
  have H (t : ℝ) : HasDerivAt (fun s => 2*C * exp (s/2)) (C * exp (t/2)) t := by
    convert! (((hasDerivAt_id' t).div_const 2).exp.const_mul (2*C)) using 1
    ring
  have h0 : ‖g (-T)‖ ≤ 2*C * exp (-T/2) := by simp [g,hz]; positivity
  have h (s : ℝ) (hs : s ∈ Ico (-T) 0) : ‖-f' (-s)‖ ≤ C * exp (s/2) := by
    simpa using! hb (-s) ⟨neg_nonneg.mpr hs.2.le,neg_le.mp hs.1⟩
  intro t ht
  have hr := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s _ => (he s).continuousAt.continuousWithinAt)
    (fun s _ => (he s).hasDerivWithinAt) h0 H h
    (show -t ∈ Icc (-T) 0 from ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩)
  simpa only [g,neg_neg] using! hr

def HalfBound (γ : ℝ → State n) (B T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ k : ℝ, k = 1 ∨ k = 2 →
    ∀ θ, |mode (γ t).1 k θ| ≤ B * exp (-t/2)

def terminal (γ : ℝ → State n) (T : ℝ) : State n := free (γ T) (-T)

lemma match_terminal (γ : ℝ → State n) (T : ℝ) :
    γ T = free (terminal γ T) T := by
  simp [terminal,free,add_assoc]

lemma position_error (hk : Small κ) {γ : ℝ → State n} (hg : Motion κ γ)
    (hB : 0 ≤ B) (h : HalfBound γ B T) :
    ∀ t ∈ Icc 0 T,
      ‖(γ t).1 - (free (terminal γ T) t).1‖ ≤ B/8 * exp (-t/2) := by
  let z := terminal γ T
  have hend : γ T = free z T := match_terminal _ _
  let d (s : ℝ) := (γ s).1 - (free z s).1
  let v (s : ℝ) := (γ s).2 - z.2
  have hd (s : ℝ) : HasDerivAt d (v s) s := by
    have hc : HasDerivAt (fun t : ℝ => z.1 + t • z.2) z.2 s := by
      simpa using! ((hasDerivAt_id' s).smul_const z.2).const_add z.1
    exact (hg.dx s).sub hc
  have hv (s : ℝ) : HasDerivAt v (acc κ (γ s).1) s := (hg.dv s).sub_const z.2
  have hd0 : d T = 0 := by simp [d,hend]
  have hv0 : v T = 0 := by simp [v,hend,free]
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) : ‖acc κ (γ s).1‖ ≤ B/32*exp (-s/2) := by
    apply (acc_modes_bound κ _ (h s hs 1 (Or.inl rfl)) (h s hs 2 (Or.inr rfl))
      (by positivity) (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right hk.abs_le (by positivity : 0 ≤
      2*(B*exp (-s/2))+B*exp (-s/2))).trans
    linarith [show 0 ≤ B*exp (-s/2) by positivity]
  have hvb := reversed_half (show 0 ≤ B/32 by positivity) hv hv0 hb
  have hdb := reversed_half (show 0 ≤ 2*(B/32) by positivity) hd hd0 hvb
  rw [show 2*(2*(B/32))=B/8 by ring] at hdb
  exact hdb

variable [NeZero n]

lemma modal_error (hk : Small κ) {γ : ℝ → State n} (hg : Motion κ γ)
    (hB : 0 ≤ B) (h : HalfBound γ B T)
    {t k : ℝ} (ht : t ∈ Icc 0 T) (hk' : k = 1 ∨ k = 2) (θ : ℝ) :
    |mode (γ t).1 k θ - mode (free (terminal γ T) t).1 k θ| ≤ B/4*exp (-t/2) := by
  have h₀ : |k| ≤ 2 := by rcases hk' with rfl|rfl <;> norm_num
  apply (mode_lip _ _ _ _).trans
  apply (mul_le_mul h₀ (position_error hk hg hB h t ht) (norm_nonneg _) (by norm_num)).trans_eq
  ring

lemma free_half (hk : Small κ) {γ : ℝ → State n} (hg : Motion κ γ)
    (hB : 0 ≤ B) (h : HalfBound γ B T) :
    HalfBound (free (terminal γ T)) (5/4*B) T := by
  intro t ht k hk' θ
  have hx := abs_sub_abs_le_abs_sub (mode (free (terminal γ T) t).1 k θ) (mode (γ t).1 k θ)
  rw [abs_sub_comm] at hx
  linarith [modal_error hk hg hB h ht hk' θ,h t ht k hk' θ]

end Gases.RingGas.Maxwell.Turan
