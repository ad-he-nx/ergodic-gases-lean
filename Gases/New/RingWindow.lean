module

public import Gases.New.RingTruncate
public import Gases.New.RingResult

@[expose] public section
/-! A longer damping window through times of order N^(2/5). The construction
controls the two forced modes, independently of any continuum approximation. -/
noncomputable section
namespace Gases.RingGas
open Real Set Metric MeasureTheory
variable {n r : ℕ} {κ ε : ℝ} {p : ℕ → ℝ} {z : State n}

theorem duration_bounds (hr : 1 ≤ r) :
    3*(r:ℝ)^2 ≤ duration r ∧ duration r ≤ 5*(r:ℝ)^2 := by
  obtain ⟨hl,hu⟩ := order_bound hr
  have hs : 2*(r:ℝ)^2 ≤ scale r :=
    le_of_sq_le_sq (by nlinarith [scale_sq r]) (scale_pos r).le
  have ht : scale r ≤ 5/2*(r:ℝ)^2 :=
    le_of_sq_le_sq (by nlinarith [scale_sq r,show (0:ℝ) ≤ (r:ℝ)^4 by positivity])
      (by positivity)
  have he := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (scale_pos r).le
  have hf := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (scale_pos r).le
  unfold duration
  constructor <;> linarith

lemma transform_start (hp : Walk (order r) p) : transform r p 0 = 1 := by
  simpa [transform] using! hp.total

lemma transform_end (p : ℕ → ℝ) (r : ℕ) :
    transform r p (duration r/scale r) = 0 := by
  simp only [transform,duration,mul_div_cancel_right₀ _ (scale_pos r).ne',
    frequency_end,mul_zero,Finset.sum_const_zero]

lemma transform_bound (hr : 1 ≤ r) (hp : Walk (order r) p)
    (he : ∀ t, ∑ j ∈ Finset.range (order r+1), p j * cosh (t * stepVal (order r) j) =
      cosh t ^ (order r)) {t : ℝ} (ht : t ∈ Icc 0 (duration r)) :
    |transform r p (t/scale r)| ≤ 6 * exp (-t) := by
  have h := mgf_tail hr hp he (t/scale r) 0
  simp only [add_zero,cos_zero,mul_one] at h
  have hg := gaussian_envelope (m := order r) (scale_pos r) (scale_sq r).le ht
  have h1 : t ≤ 5*(r:ℝ)^2 := ht.2.trans (duration_bounds hr).2
  have h2 : (1:ℝ) ≤ (r:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hr)
  have h3 : 2*exp (-(6*(r:ℝ)^2)) ≤ exp (-t) := by
    have hu : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_exp]; linarith
  unfold transform
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,hg.1,hg.2,exp_pos (-t)]

variable [NeZero n]

lemma clipped_first (hz : Beam z n (fun s => n*(ε/2)*transform r p (s/scale r)))
    (s θ : ℝ) : mode (free z s).1 1 θ = ε/2 * transform r p (s/scale r) * cos θ := by
  rw [mode_raw,hz.one]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

lemma clipped_terminal (hz : Beam z n (fun s => n*(ε/2)*transform r p (s/scale r)))
    (κ : ℝ) : free z (duration r) ∈ shell κ n := by
  rw [shell_iff]
  refine ⟨hz.mom,?_⟩
  simp only [available,contrast,power,clipped_first hz,transform_end,second_profile hz]
  change (∑ i, z.2 i ^ 2) = _
  rw [hz.sq]
  ring

theorem long_ball (hr : 1 ≤ r) (hn : 4096*r^5 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ x ∈ shell κ n, ∀ q ∈ ball x (min (ε/10) (exp (-2*duration r))),
      Damped hk ε (duration r) q := by
  obtain ⟨p,hp,he⟩ := walk_mgf (order r)
  obtain ⟨z,hz⟩ := clipped_profile hr hn hε hε' hp
  let T := duration r
  let x := startFrom hk z T
  have h : ∀ s ∈ Icc 0 T, ∀ θ, |mode (free z s).1 1 θ| ≤ 3*ε*exp (-s) := by
    intro s hs θ
    rw [clipped_first hz,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < ε/2)]
    apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
    exact (mul_le_mul_of_nonneg_left (transform_bound hr hp he hs)
      (by positivity : 0 ≤ ε/2)).trans_eq (by ring)
  have hc := free_mode_criterion hk (duration_pos r).le (by positivity : 0 ≤ 3*ε)
    h (fun s _ θ => second_profile hz s θ)
  have hx : ‖x-z‖ ≤ 2*κ*(3*ε) := by
    simpa [x,T] using! hc.1 0 ⟨le_rfl,(duration_pos r).le⟩
  have hz0 : mode z.1 1 0 = ε/2 := by simpa [transform_start hp] using! clipped_first hz 0 0
  have hx' : |mode x.1 1 0 - ε/2| ≤ 2*κ*(3*ε) := by
    rw [← hz0]; simpa using! (mode_error (p := x) (q := z) 1 0).trans
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  refine ⟨x,terminal_in_shell hk (clipped_terminal hz κ),?_⟩
  intro q hq
  rw [mem_ball,dist_eq_norm,lt_min_iff] at hq
  constructor
  · have hq' := mode_error (p := q) (q := x) 1 0
    rw [abs_one,one_mul] at hq'
    nlinarith [(abs_le.mp hq').1,(abs_le.mp hx').1,hq.1,
      mul_le_mul_of_nonneg_right hk.2 hε.le]
  intro t ht θ
  exact ((hc.2 q hq.2.le t ht).2 θ).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hk.2 hε.le])
      (exp_pos _).le)

theorem long_open (hr : 1 ≤ r) (hn : 4096*r^5 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ U : Set (Gas n), IsOpen U ∧ 0 < shellLaw κ n (U ∩ level κ n) ∧
      ∀ p ∈ U ∩ level κ n, PhysicalDamping hk ε (duration r) p := by
  obtain ⟨x,hx,hb⟩ := long_ball hr hn hk hε hε'
  let a := min (ε/10) (exp (-2*duration r))
  let U := cover '' ball x a
  have hu : IsOpen U := cover_open _ isOpen_ball
  have hs : (U ∩ level κ n).Nonempty :=
    ⟨cover x,mem_image_of_mem _ (mem_ball_self (by unfold a; positivity)),(level_cover_iff x).mpr hx⟩
  have hh : 2 ≤ n := le_trans (by have := Nat.one_le_pow 5 r hr; omega) hn
  have heq : (U ∩ level κ n : Set (Gas n)) =ᵐ[shellLaw κ n] U := by
    filter_upwards [shell_support hk hh] with p h
    exact and_iff_left h
  refine ⟨U,hu,by rw [measure_congr heq]; exact shell_open_pos hk hu hs,?_⟩
  rintro _ ⟨⟨q,hq,rfl⟩,_⟩
  simpa only [PhysicalDamping,physical_cover,observable_cover,Nat.cast_one,Nat.cast_ofNat,Damped]
    using hb q hq

omit [NeZero n] in
lemma choose_order (hn : 4096 ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ 4096*r^5 ≤ n ∧ n < 4096*(r+1)^5 := by
  have he : ∃ k : ℕ, n < 4096*(k+1)^5 := by
    refine ⟨n,?_⟩
    have h : n+1 ≤ (n+1)^5 := Nat.le_self_pow (by decide : 5 ≠ 0) _
    omega
  let k := Nat.find he
  have hh : n < 4096*(k+1)^5 := Nat.find_spec he
  have hp : k ≠ 0 := by intro h; rw [h] at hh; norm_num at hh; omega
  have hsmall : ¬ n < 4096*(k-1+1)^5 := Nat.find_min he (show k-1 < k by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hsmall
  exact ⟨k,by omega,le_of_not_gt hsmall,hh⟩

/-- On a positive-probability relatively open part of the exact shell,
the first harmonic starts macroscopically nonzero and both forced harmonics
decay exponentially throughout an interval at least proportional to N^(2/5).
No ergodicity or continuum approximation assumption is made. -/
theorem long_relaxation (hn : 4096 ≤ n) (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ (T : ℝ) (U : Set (Gas n)), 0 < T ∧ (n:ℝ)^2 ≤ (131072:ℝ)^2*T^5 ∧
      (409600000 ≤ n → (n:ℝ) ≤ 512*T^3) ∧
      IsOpen U ∧ 0 < shellLaw κ n (U ∩ level κ n) ∧
      ∀ p ∈ U ∩ level κ n, PhysicalDamping hk ε T p := by
  obtain ⟨r,hr,hN,hu⟩ := choose_order hn
  obtain ⟨U,hU,hs,hd⟩ := long_open hr hN hk hε hε'
  have hl := (duration_bounds hr).1
  have hb : (n:ℝ) < 4096*((r:ℝ)+1)^5 := by exact_mod_cast hu
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hR : (n:ℝ) ≤ 131072*(r:ℝ)^5 := by
    have h : ((r:ℝ)+1)^5 ≤ (2*(r:ℝ))^5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith
  refine ⟨duration r,U,duration_pos r,?_,?_,hU,hs,hd⟩
  · have h : (r:ℝ)^2 ≤ duration r := by nlinarith
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2,pow_le_pow_left₀ (sq_nonneg _) h 5]
  intro hn'
  have h10 : 10 ≤ r := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show r+1 ≤ 10 by omega) 5
    norm_num at h'
    omega
  have h₀ : (10:ℝ) ≤ r := by exact_mod_cast h10
  have h₁ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (r:ℝ)^5 by positivity)
  have h₂ := pow_le_pow_left₀ (by positivity) hl 3
  linarith [show 0 ≤ (r:ℝ)^5 by positivity]

end Gases.RingGas
