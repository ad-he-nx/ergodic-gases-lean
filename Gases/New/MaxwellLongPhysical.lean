module

public import Gases.New.MaxwellLongDynamics
public import Gases.New.MaxwellLongChoice

@[expose] public section
/-! Detected states form open permutation-invariant sets of the
claimed size. Both law bounds hold separately on every angle fiber. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (g : Scale) {ε α κ : ℝ} {n : ℕ}

lemma longRadius (hε : 0 < ε) (hn : (n:ℝ)=g.N) :
    exp (-(40+2*|log ε|)*n*horizon g) ≤
      (min (ε/10) (exp (-2*horizon g))/(256*n))^(2*n) := by
  let T := horizon g
  let a := min (ε/10) (exp (-2*T))
  have hr' := Np g
  have hn' : 0 < (n:ℝ) := hn.symm ▸ (by positivity : 0 < g.N)
  have hT : 3 ≤ T := by unfold T; linarith [large g]
  have ha : 0 < a := by unfold a; positivity
  have hN : log n ≤ 8*T := by
    rw [hn]
    have h : log g.N ≤ T := g.late
    linarith
  have hl : -(|log ε|+9+2*T) ≤ log a := by
    have h₁ : -(|log ε|+9+2*T) ≤ log (ε/10) := by
      rw [log_div hε.ne' (by norm_num)]
      linarith [neg_le_abs (log ε),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    have h₂ : -(|log ε|+9+2*T) ≤ log (exp (-2*T)) := by
      rw [Real.log_exp]
      linarith [abs_nonneg (log ε)]
    unfold a
    rcases le_total (ε/10) (exp (-2*T)) with he|he
    · rw [min_eq_left he]; exact h₁
    · rw [min_eq_right he]; exact h₂
  have h : -(20+|log ε|)*T ≤ log (a/(256*n)) := by
    rw [Real.log_div ha.ne' (by positivity),Real.log_mul (by norm_num) hn'.ne',
      show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
    norm_num
    nlinarith [abs_nonneg (log ε),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact le_trans (by unfold T; apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(n:ℝ) by positivity))


def Relaxation (hk : Small κ) (ε T : ℝ) (err : ℝ → ℝ)
    [NeZero n] (U : Set (Gas n)) : Prop :=
  IsOpen U ∧
  (∀ σ : Equiv.Perm (Fin n), ∀ p : Gas n, relabel σ p ∈ U ↔ p ∈ U) ∧
  (∀ μ : Measure (Gas n), Scattering.choiceLaw κ μ →
    ENNReal.ofReal (exp (-(200+10*|log ε|)*n*T)) ≤ μ (U ∩ level κ n) ∧
    μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-(n:ℝ)*T/2))) ∧
  ∀ p ∈ U, ε/3 < (Z p 1).re ∧
    ∀ t ∈ Icc 0 T,
      ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ 16*exp (-t) ∧
      wasserstein equilibrium (physical hk t p) ≤ err t

theorem finite [NeZero n] (hn : (n:ℝ) = g.N) (hn' : 4096 ≤ n)
    (hM : moment₁₀ ≤ g.R) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (hbig : 600 < ε*n) :
    ∃ U : Set (Gas n), Relaxation hk ε (horizon g) (fun t => 3704/g.q+138/(1+t)) U := by
  let a := min (ε/10) (exp (-2*horizon g))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ ε/10 := min_le_left _ _
  have hu : a ≤ exp (-2*horizon g) := min_le_right _ _
  have ht : 3 ≤ horizon g := by linarith [large g]
  obtain ⟨x,hx,hs,hd,hf⟩ := start g hM hk hε hε' hn
  refine ⟨orbitPatch x (a/n/n/n/n),orbitPatch_open _ _,
    fun σ p => orbitPatch_permutation σ p _ _,?_,?_⟩
  · exact patch_size hn' hk hx ha (by linarith) hu ht (longRadius g hε hn)
  intro p hp
  have H := patch_dynamics hn' hk ha ha' hu hbig hs hd hp
  refine ⟨H.1,fun t ht => ⟨(H.2 t ht).2,?_⟩⟩
  have hz : π/n ≤ 4/g.q :=
    div_le_div₀ (by norm_num) Real.pi_lt_four.le (qp g) (by linarith [xlarge g])
  apply control_iff.mp
  apply ((hf t ht).near (H.2 t ht).1).mono
  have hx := exp_inv ht.1
  simp only [div_eq_mul_inv,one_mul] at hz hx ⊢
  linarith only [hz,hx]

theorem powers (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : 0 < α) (ha' : α < 2/5) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ U : Set (Gas n),
      Relaxation hk ε (extent α n) (tolerance α n) U := by
  have hL : Tendsto (fun n : ℕ => ε*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [choose_scale ha ha',eventually_ge_atTop 4096,
    hL.eventually (eventually_gt_atTop 600)] with n hs hn hl
  intro inst
  obtain ⟨g,hg,hT,hM,hu⟩ := hs
  obtain ⟨U,ho,hπ,hμ,h⟩ := finite g hg hn hM hk hε hε' hl
  rw [← hT]
  refine ⟨U,ho,hπ,hμ,fun p hp => ⟨(h p hp).1,fun t ht => ⟨((h p hp).2 t ht).1,?_⟩⟩⟩
  apply ((h p hp).2 t ht).2.trans
  have h₀ := ht.1
  unfold tolerance
  have he := hu t ht
  simp only [div_eq_mul_inv,one_mul] at he ⊢
  linarith only [he,show 0 ≤ (1+t)⁻¹ by positivity, show 0 ≤ (n:ℝ)^(-decay α) by positivity]

end Gases.RingGas.Maxwell.Long
