module

public import Gases.New.RingFinal
public import Gases.New.ConcentrationForce
public import Gases.New.RingHarmonics

@[expose] public section
/-! A continuous-time equilibrium estimate on exponentially long intervals. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
variable {ε : ℝ}

lemma shell_mean_speed [NeZero n] (hk : Small κ) {p : State n} (hp : p ∈ shell κ n) :
    ∑ i, |p.2 i| ≤ 2 * n := by
  have H := ((shell_iff κ p.1 p.2).mp hp).2
  have h := (available_bound hk p.1).2.trans
    (by linarith [hk.2] : 1+κ ≤ 3)
  have he := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have q (i : Fin n) : 2*|p.2 i| ≤ (p.2 i)^2 + 1 := by
    nlinarith [sq_nonneg (|p.2 i|-1), sq_abs (p.2 i)]
  have g := Finset.sum_le_sum (s := Finset.univ) (fun i _ => q i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, H] at g
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at g
  linarith

theorem mode_variation [NeZero n] (hk : Small κ) {p : Gas n}
    (hp : p ∈ level κ n) (k : ℕ) (θ s t : ℝ) :
    |observable (physical hk t p) k θ - observable (physical hk s p) k θ| ≤
      (2*k:ℝ) * |t-s| := by
  let q := sectionMap p
  let f (z : ℝ) := mode (flow hk z q).1 k θ
  let d (z : ℝ) (i : Fin n) :=
    -sin ((k:ℝ)*(flow hk z q).1 i + θ) * ((k:ℝ)*(flow hk z q).2 i)
  have hd (z : ℝ) : HasDerivAt f ((n:ℝ)⁻¹ * ∑ i, d z i) z := by
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      ((((trajectory hk q).x z i).const_mul (k:ℝ)).add_const θ).cos)).const_mul _
  have hb (z : ℝ) : ‖(n:ℝ)⁻¹ * ∑ i, d z i‖ ≤ 2*k := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
      inv_mul_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ)<n)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hs := shell_mean_speed hk (flow_shell hk z (p := q) hp)
    calc
      _ ≤ ∑ i, (k:ℝ)*|(flow hk z q).2 i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [show |d z i| = _ from abs_mul _ _,abs_neg,abs_mul,
          abs_of_nonneg (show (0:ℝ) ≤ k from Nat.cast_nonneg k)]
        exact mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)
      _ = (k:ℝ) * ∑ i, |(flow hk z q).2 i| := (Finset.mul_sum _ _ _).symm
      _ ≤ (k:ℝ) * (2*n) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have H : ‖f t - f s‖ ≤ (2*k:ℝ) * ‖t-s‖ :=
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => hb z) trivial trivial
  rw [physical,physical,observable_cover,observable_cover]
  simpa only [Real.norm_eq_abs] using! H

def largeMode (n : ℕ) (ε : ℝ) : Set (Gas n) :=
  {p | ∃ θ, ε ≤ |observable p 1 θ| ∨ ε ≤ |observable p 2 θ|}

lemma grid_detect [NeZero n] (hk : Small κ) (hε : 0 < ε) {p : Gas n}
    (hp : p ∈ level κ n) {t : ℝ} (ht : 0 ≤ t)
    (h : physical hk t p ∈ largeMode n (2*ε)) :
    physical hk (⌊t/(ε/4)⌋₊*(ε/4)) p ∈ largeMode n ε := by
  let s := (⌊t/(ε/4)⌋₊:ℝ)*(ε/4)
  have h0 : s ≤ t := (le_div_iff₀ (by positivity : (0:ℝ)<ε/4)).mp
    (Nat.floor_le (by positivity))
  have h1 := (div_lt_iff₀ (by positivity : (0:ℝ)<ε/4)).mp
    (Nat.lt_floor_add_one (t/(ε/4)))
  have hb : |t-s| ≤ ε/4 := by
    rw [abs_of_nonneg (sub_nonneg.mpr h0)]
    unfold s
    linarith
  obtain ⟨θ,hθ⟩ := h
  refine ⟨θ,?_⟩
  have D (k : ℕ) := (abs_sub_abs_le_abs_sub _ _).trans (mode_variation hk hp k θ s t)
  rcases hθ with hθ|hθ
  · left
    have H := D 1
    norm_num at H
    change ε ≤ |observable (physical hk s p) 1 θ|
    linarith
  · right
    have H := D 2
    norm_num at H
    change ε ≤ |observable (physical hk s p) 2 θ|
    linarith



/-- Over exponentially many time units an equilibrium sample is unlikely
to develop even a single large excursion in either force harmonic. -/
theorem exponential_window [NeZero n] (hk : Small κ) (hn : 3 ≤ n) (hε : 0 < ε) :
    shellLaw κ n {p | ∃ t ∈ Icc 0 (ε/4 * exp ((n:ℝ)*ε^2/16)),
      2*ε ≤ max ‖Z (physical hk t p) 1‖ ‖Z (physical hk t p) 2‖} ≤
      ENNReal.ofReal (256*exp (-(n:ℝ)*ε^2/16)) := by
  let X := (n:ℝ)*ε^2/16
  let M := ⌊exp X⌋₊
  let B (j : ℕ) := physical hk ((j:ℝ)*(ε/4)) ⁻¹' largeMode n ε
  have U (j : ℕ) : shellLaw κ n (B j) ≤ ENNReal.ofReal (128*exp (-(n:ℝ)*ε^2/8)) :=
    ((shell_invariant hk (by omega : 2 ≤ n) ((j:ℝ)*(ε/4))).measure_preimage_le
      (largeMode n ε)).trans (equilibrium_threshold hk hn hε.le)
  apply le_trans (b := shellLaw κ n (⋃ j ∈ Finset.range (M+1), B j))
  · apply measure_mono_ae
    filter_upwards [shell_support hk (by omega : 2 ≤ n)] with p hp
    rintro ⟨t,ht,h⟩
    have H : ⌊t/(ε/4)⌋₊ ≤ M := Nat.floor_mono ((div_le_iff₀ (by positivity)).mpr
      (show t ≤ exp X*(ε/4) by rw [mul_comm];exact ht.2))
    refine mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le H),
      grid_detect hk hε hp ht.1 ?_⟩
    rcases le_max_iff.mp h with h | h
    · refine ⟨-(Z (physical hk t p) 1).arg, Or.inl ?_⟩
      rw [observable_max,abs_of_nonneg (norm_nonneg _)]
      exact h
    · refine ⟨-(Z (physical hk t p) 2).arg, Or.inr ?_⟩
      rw [observable_max,abs_of_nonneg (norm_nonneg _)]
      exact h
  · apply (measure_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum (fun j _ => U j)).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hM : ((M+1:ℕ):ℝ) ≤ 2*exp X := by
      push_cast
      have : (M:ℝ) ≤ exp X := Nat.floor_le (exp_pos X).le
      linarith [one_le_exp (show 0≤X by unfold X; positivity)]
    apply (mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ 128*exp (-(n:ℝ)*ε^2/8))).trans
    rw [show 2*exp X*(128*exp (-(n:ℝ)*ε^2/8)) =
      256*(exp X * exp (-(n:ℝ)*ε^2/8)) by ring, ← Real.exp_add,
      show X + -(n:ℝ)*ε^2/8 = -(n:ℝ)*ε^2/16 by unfold X; ring]

end Gases.RingGas
