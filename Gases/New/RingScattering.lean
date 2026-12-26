module

public import Gases.New.RingSimultaneous

@[expose] public section
/-! A deterministic comparison with free flight for the entire phase-space
sample, terminally matched with the same labels. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
variable {T : ℝ}

private lemma terminal_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hz : f T = 0)
    (hb : ∀ t ∈ Icc 0 T, ‖f' t‖ ≤ C * exp (-t)) :
    ∀ t ∈ Icc 0 T, ‖f t‖ ≤ C * exp (-t) := by
  let g (t : ℝ) := f (-t)
  have he (t : ℝ) : HasDerivAt g (-f' (-t)) t := by
    simpa only [g,Function.comp_def,neg_smul,one_smul] using! (hd (-t)).scomp t (hasDerivAt_id' t).neg
  have B (t : ℝ) : HasDerivAt (fun s => C * exp s) (C * exp t) t :=
    (Real.hasDerivAt_exp t).const_mul C
  have h0 : ‖g (-T)‖ ≤ C * exp (-T) := by simp [g,hz]; positivity
  have h (s : ℝ) (hs : s ∈ Ico (-T) 0) : ‖-f' (-s)‖ ≤ C * exp s := by
    simpa using! hb (-s) ⟨neg_nonneg.mpr hs.2.le,neg_le.mp hs.1⟩
  intro t ht
  have hr := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s _ => (he s).continuousAt.continuousWithinAt)
    (fun s _ => (he s).hasDerivWithinAt) h0 B h
    (show -t ∈ Icc (-T) 0 from ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩)
  simpa only [g,neg_neg] using! hr

lemma projected (p : State n) (k : ℕ) (θ : ℝ) : |mode p.1 k θ| ≤ ‖Z (cover p) k‖ := by
  rw [←observable_cover,observable_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem scattering [NeZero n] (hk : Small κ) {p : Gas n}
    (modes : ∀ s ∈ Icc 0 T, ‖Z (physical hk s p) 1‖ + ‖Z (physical hk s p) 2‖ ≤ 16*exp (-s)) :
    ∃ z : State n, physical hk T p = cover (free z T) ∧
      ∀ t ∈ Icc 0 T,
        ‖flow hk t (sectionMap p) - free z t‖ ≤ 32*κ*exp (-t) ∧
        W₁ (physical hk t p) (cover (free z t)) ≤ 64*κ*exp (-t) := by
  let γ (s : ℝ) := flow hk s (sectionMap p)
  let z := free (γ T) (-T)
  have hend : γ T = free z T := by simp [z,free]
  have hg : Motion κ γ := trajectory hk _
  let d (s : ℝ) := (γ s).1 - (free z s).1
  let v (s : ℝ) := (γ s).2 - z.2
  have hd (s : ℝ) : HasDerivAt d (v s) s := by
    have hc : HasDerivAt (fun t : ℝ => z.1 + t • z.2) z.2 s := by
      simpa using! ((hasDerivAt_id' s).smul_const z.2).const_add z.1
    exact (hg.dx s).sub hc
  have hv (s : ℝ) : HasDerivAt v (acc κ (γ s).1) s := (hg.dv s).sub_const z.2
  have hd0 : d T = 0 := by simp [d,hend]
  have hv0 : v T = 0 := by simp [v,hend,free]
  have bound (s : ℝ) (hs : s ∈ Icc 0 T) : ‖acc κ (γ s).1‖ ≤ 32*κ*exp (-s) := by
    have h := acc_modes_bound κ (γ s).1
      (a := ‖Z (cover (γ s)) 1‖) (b := ‖Z (cover (γ s)) 2‖)
      (by simpa only [Nat.cast_one] using! projected (γ s) 1)
      (by simpa only [Nat.cast_ofNat] using! projected (γ s) 2)
      (norm_nonneg _) (norm_nonneg _)
    rw [abs_of_pos hk.1] at h
    apply h.trans
    rw [show 32*κ*exp (-s) = κ*(32*exp (-s)) by ring]
    apply mul_le_mul_of_nonneg_left _ hk.1.le
    have h' : ‖Z (cover (γ s)) 1‖ + ‖Z (cover (γ s)) 2‖ ≤ 16*exp (-s) := modes s hs
    linarith [norm_nonneg (Z (cover (γ s)) 1)]
  have hc : 0 ≤ 32*κ := mul_nonneg (by norm_num) hk.1.le
  have hvb := terminal_comparison hc hv hv0 bound
  have hdb := terminal_comparison hc hd hd0 hvb
  refine ⟨z,congrArg cover hend,fun t ht => ?_⟩
  have hh : ‖γ t - free z t‖ ≤ 32*κ*exp (-t) := by
    rw [Prod.norm_def]
    exact max_le (hdb t ht) (hvb t ht)
  exact ⟨hh,(same_bound (free z t) (γ t)).trans (by linarith)⟩

end Gases.RingGas
