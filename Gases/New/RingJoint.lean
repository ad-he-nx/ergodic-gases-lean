module

public import Gases.New.RingBand

@[expose] public section
/-! A permutation-invariant preparation valid on every conserved-angle fiber,
with a common finite reference trajectory. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
variable [NeZero n] {a T ε : ℝ} {x : State n}

omit [NeZero n] in
lemma Z_rotate (p : Gas n) (b : Angle) (k : ℕ) :
    ‖Z (rotateGas b p) k‖ = ‖Z p k‖ := by
  have H (q : Gas n) (c : Angle) : ‖Z (rotateGas c q) k‖ ≤ ‖Z q k‖ := by
    obtain ⟨r,rfl⟩ : ∃ r : ℝ, (r : Angle) = c := QuotientAddGroup.mk_surjective c
    rw [←observable_max,observable_rotate,observable_re]
    apply (le_abs_self _).trans
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  refine le_antisymm (H p b) ?_
  simpa only [rotate_add,neg_add_cancel,show rotateGas 0 p = p by
    simp [rotateGas,show spin n 0 = 0 by rfl]] using H (rotateGas b p) (-b)

lemma patch_size (hn : 4096 ≤ n) (hk : Small κ)
    (hx : x ∈ shell κ n) (ha : 0 < a) (ha' : 2*a ≤ 1) (hu : a ≤ exp (-2*T)) (hT : 3 ≤ T)
    (hlo : exp (-(40+2*|log ε|)*n*T) ≤ (a/(256*n))^(2*n))
    (μ : Measure (Gas n)) (hμ : μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ)) :
    ENNReal.ofReal (exp (-(200+10*|log ε|)*n*T)) ≤
      μ (orbitPatch x (a/n/n/n/n) ∩ level κ n) ∧
    μ (orbitPatch x (a/n/n/n/n) ∩ level κ n) ≤ ENNReal.ofReal (exp (-(n:ℝ)*T/2)) := by
  let d := a/n/n/n/n
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := by unfold d; linarith [thin_bound hn ha]
  have hs : ∀ᵐ p ∂μ, p ∈ level κ n := by
    rcases hμ with rfl|⟨γ,rfl⟩
    · exact shell_support hk (by omega)
    · exact (conditioned_support hk (by omega) γ).mono fun _ h => h.1
  have he : (orbitPatch x d ∩ level κ n : Set (Gas n)) =ᵐ[μ] orbitPatch x d := by
    filter_upwards [hs] with p hp
    exact and_iff_left hp
  rw [measure_congr he]
  refine ⟨?_,(measure_mono (orbitPatch_sub x d)).trans (perm_upper hn hk x ha ha' hu hT μ hμ)⟩
  have hV : shellLaw κ n (cover '' ball x d) ≤ μ (orbitPatch x d) := by
    rcases hμ with rfl|⟨γ,rfl⟩
    · exact measure_mono fun p hp => (orbitPatch_contains hp).1
    · rw [conditioned,Measure.map_apply (tune_meas γ) (orbitPatch_open x d).measurableSet]
      exact measure_mono fun p hp => (orbitPatch_contains hp).2 γ
  apply le_trans _ ((shell_lower (by omega) hk hx hd hd').trans hV)
  apply ENNReal.ofReal_le_ofReal
  have h : (a/(256*n))^5 ≤ d/(256*n) := by
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    unfold d
    field_simp
    nlinarith [pow_le_one₀ ha.le (by linarith) (n:=4)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h (2*n))
  rw [←pow_mul,Nat.mul_comm 5,pow_mul]
  convert! pow_le_pow_left₀ (exp_pos _).le hlo 5 using 1
  rw [←Real.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma patch_dynamics (hn : 4096 ≤ n) (hk : Small κ)
    (ha : 0 < a) (ha' : a ≤ ε/10) (hu : a ≤ exp (-2*T)) (hlarge : 600 < ε*n)
    (start : ε/3 + ε/10 ≤ observable (cover x) 1 0)
    (decay : ∀ t ∈ Icc 0 T, ∀ θ,
      |observable (physical hk t (cover x)) 1 θ| + |observable (physical hk t (cover x)) 2 θ|
        ≤ 5*exp (-t))
    {p : Gas n} (hp : p ∈ orbitPatch x (a/n/n/n/n)) :
    ε/3 < (Z p 1).re ∧ ∀ t ∈ Icc 0 T,
      W₁ (physical hk t p) (physical hk t (cover x)) ≤ exp (-t) + π/n ∧
      ‖Z (physical hk t p) 1‖ + ‖Z (physical hk t p) 2‖ ≤ 16*exp (-t) := by
  obtain ⟨b,hb,h⟩ := orbitPatch_near hn ha hp
  have hh : π/n < ε/150 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
    linarith [pi_lt_four]
  have ht₀ := h.trans (show a/2 ≤ exp (-2*T) by linarith)
  constructor
  · have H := mode_W₁ p (cover x) (show 0 < 1 by decide) 0
    rw [Nat.cast_one,one_mul] at H
    rw [show (Z p 1).re = observable p 1 0 by simp [observable_re]]
    linarith [(abs_le.mp H).1,W₁_shift p (cover x) b]
  intro t ht
  have hh' : W₁ (physical hk t (rotateGas b p)) (physical hk t (cover x)) ≤ exp (-t) :=
    (empirical_stability hk _ _ ht.1).trans
      ((mul_le_mul_of_nonneg_right ht₀ (exp_pos _).le).trans (by
        rw [←exp_add]; exact exp_le_exp.mpr (by linarith [ht.2])))
  rw [physical_rotate] at hh'
  refine ⟨(W₁_shift _ _ b).trans (add_le_add hh' hb),?_⟩
  let q := physical hk t (rotateGas b p)
  have he (θ : ℝ) : |observable q 1 θ| + |observable q 2 θ| ≤ 8*exp (-t) :=
    (perturb_modes hk _ _ ht ht₀ θ).trans (by linarith [decay t ht θ])
  have h₁ := (le_add_of_nonneg_right (abs_nonneg _)).trans (he (-(Z q 1).arg))
  have h₂ := (le_add_of_nonneg_left (abs_nonneg _)).trans (he (-(Z q 2).arg))
  rw [observable_max,abs_of_nonneg (norm_nonneg _)] at h₁ h₂
  unfold q at h₁ h₂
  rw [physical_rotate,Z_rotate] at h₁ h₂
  linarith

end Gases.RingGas
