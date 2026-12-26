module

public import Gases.New.RingJoint

@[expose] public section
/-! Two polynomial time scales. The same set at each scale is open,
invariant under relabeling, and has two-sided probabilities on every
total-angle fiber. The comparison system is finite. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
variable [NeZero n] {r : ℕ} {ε : ℝ}

def Simultaneous (hk : Small κ) (n : ℕ) [NeZero n] (ε T : ℝ) : Prop :=
  ∃ (x : Gas n) (U : Set (Gas n)), x ∈ level κ n ∧ IsOpen U ∧
    (∀ σ : Equiv.Perm (Fin n), ∀ p : Gas n, relabel σ p ∈ U ↔ p ∈ U) ∧
    (∀ μ : Measure (Gas n), μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ) →
      ENNReal.ofReal (exp (-(200+10*|log ε|)*n*T)) ≤ μ (U ∩ level κ n) ∧
      μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-(n:ℝ)*T/2))) ∧
    ∀ p ∈ U, ε/3 < (Z p 1).re ∧ ∀ t ∈ Icc 0 T,
      W₁ (physical hk t p) (physical hk t x) ≤ exp (-t) + π/n ∧
      ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ 16*exp (-t)

lemma simultaneous_of_order (hr : 1 ≤ r) (hN : 4096*r^5 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (hlarge : 600 < ε*n)
    (hlo : exp (-(40+2*|log ε|)*n*duration r) ≤
      (min (ε/10) (exp (-2*duration r))/(256*n))^(2*n)) :
    Simultaneous hk n ε (duration r) := by
  have hn : 4096 ≤ n := by
    have H := Nat.pow_le_pow_left hr 5
    norm_num at H
    omega
  obtain ⟨x,hx,hs,hd⟩ := strong_start hr hN hk hε hε'
  let a := min (ε/10) (exp (-2*duration r))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ ε/10 := min_le_left _ _
  have hu : a ≤ exp (-2*duration r) := min_le_right _ _
  have hT : 3 ≤ duration r := by
    have h : (1:ℝ) ≤ (r:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hr)
    exact le_trans (by linarith) (duration_bounds hr).1
  exact ⟨cover x,orbitPatch x (a/n/n/n/n),(level_cover_iff x).mpr hx,orbitPatch_open _ _,
    fun σ p => orbitPatch_permutation σ p _ _,
    patch_size hn hk hx ha (by linarith) hu hT hlo,
    fun _ hp => patch_dynamics hn hk ha ha' hu hlarge hs hd hp⟩

theorem simultaneous_long (hn : 4096 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (hlarge : 600 < ε*n) :
    ∃ T : ℝ, 0 < T ∧ T^5 ≤ (n:ℝ)^2 ∧ (n:ℝ)^2 ≤ (131072:ℝ)^2*T^5 ∧
      Simultaneous hk n ε T := by
  obtain ⟨r,hr,hN,hu⟩ := choose_order hn
  have hl := (duration_bounds hr).1
  have h₀ : 4096*(r:ℝ)^5 ≤ n := by exact_mod_cast hN
  have h₁ : (n:ℝ) < 4096*((r:ℝ)+1)^5 := by exact_mod_cast hu
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hR : (n:ℝ) ≤ 131072*(r:ℝ)^5 := by
    have h : ((r:ℝ)+1)^5 ≤ (2*(r:ℝ))^5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith
  refine ⟨duration r,duration_pos r,?_,?_,simultaneous_of_order hr hN hk hε hε' hlarge
    (radius_bounds hr hR (Nat.cast_pos.mpr (NeZero.pos n)) hε).1⟩
  · have h := (duration_bounds hr).2
    linarith [pow_le_pow_left₀ (by positivity) h₀ 2,pow_le_pow_left₀ (duration_pos r).le h 5,
      show 0 ≤ (r:ℝ)^10 by positivity]
  · have h : (r:ℝ)^2 ≤ duration r := by nlinarith
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2,pow_le_pow_left₀ (sq_nonneg _) h 5]

theorem simultaneous_cube (hn : 64000000 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (hlarge : 600 < ε*n) :
    ∃ T : ℝ, 0 < T ∧ T^3 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 512*T^3 ∧
      Simultaneous hk n ε T := by
  obtain ⟨r,hr,hN,hu⟩ := sixth_order hn
  have hr₀ : 1 ≤ r := by omega
  have hN' : 4096*r^5 ≤ n :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr₀ (by decide : 5 ≤ 6))) hN
  have hl := (duration_bounds hr₀).1
  have h₀ : 4096*(r:ℝ)^6 ≤ n := by exact_mod_cast hN
  have h₁ : (n:ℝ) < 4096*((r:ℝ)+1)^6 := by exact_mod_cast hu
  have hr' : (5:ℝ) ≤ r := by exact_mod_cast hr
  have hR : (n:ℝ) ≤ 12288*(r:ℝ)^6 := by
    have h : ((r:ℝ)+1)^6 ≤ (6/5*(r:ℝ))^6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith [show 0 ≤ (r:ℝ)^6 by positivity]
  have hlo := (sixth_radius_bounds hr₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    (n:ℝ) ≤ 16384*(r:ℝ)^6) (Nat.cast_pos.mpr (NeZero.pos n)) hε).1
  refine ⟨duration r,duration_pos r,?_,?_,simultaneous_of_order hr₀ hN' hk hε hε' hlarge hlo⟩
  · have h := (duration_bounds hr₀).2
    linarith [pow_le_pow_left₀ (duration_pos r).le h 3,show 0 ≤ (r:ℝ)^6 by positivity]
  · linarith [pow_le_pow_left₀ (by positivity) hl 3,show 0 ≤ (r:ℝ)^6 by positivity]

end Gases.RingGas
