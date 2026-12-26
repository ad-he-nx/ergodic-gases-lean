module

public import Gases.New.RingSlices

@[expose] public section
/-! Keeping a fixed real projection of the initial mode on every angle
fiber. Restrict the orbit box by an open first-mode inequality. -/
noncomputable section
namespace Gases.RingGas
open Real MeasureTheory Metric Set
open scoped ENNReal
variable {n r : ℕ} {κ ε : ℝ}

lemma observable_cont (k : ℕ) (θ : ℝ) :
    Continuous (fun p : Gas n => observable p k θ) := by
  apply (cover_open.isQuotientMap cover_cont cover_onto).continuous_iff.mpr
  simp only [Function.comp_def,observable_cover,mode]
  fun_prop

variable [NeZero n]

lemma tune_mode (γ : Angle) (p : Gas n) :
    |observable (tune γ p) 1 0 - observable p 1 0| ≤ π/n := by
  let z := AddCircle.measurableEquivIco (2*π) (-π) (γ-J p)
  have he : |z.val/(n:ℝ)| ≤ π/n := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [abs_le]
    constructor <;> linarith [z.property.1,z.property.2]
  change |observable (rotateGas ((z.val/(n:ℝ) : ℝ) : Angle) p) 1 0 - observable p 1 0| ≤ _
  rw [observable_rotate,Nat.cast_one,one_mul,add_zero,observable,observable,
    mode,mode,←mul_sub,←Finset.sum_sub_distrib]
  apply mean_bound
  intro i
  apply (abs_cos_sub_cos_le _ _).trans
  simpa only [add_sub_add_left_eq_sub,sub_zero] using! he

private theorem aligned_ball (hr : 1 ≤ r) (hn : 4096*r^5 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ x ∈ shell κ n, ∀ q ∈ ball x (min (ε/10) (exp (-2*duration r))),
      17/50*ε ≤ mode q.1 1 0 ∧ Damped hk ε (duration r) q := by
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
  have hi : 17/50*ε ≤ mode q.1 1 0 := by
    have hq' := mode_error (p := q) (q := x) 1 0
    rw [abs_one,one_mul] at hq'
    nlinarith [(abs_le.mp hq').1,(abs_le.mp hx').1,hq.1,
      mul_le_mul_of_nonneg_right hk.2 hε.le]
  refine ⟨hi,by linarith,?_⟩
  intro t ht θ
  exact ((hc.2 q hq.2.le t ht).2 θ).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hk.2 hε.le])
      (exp_pos _).le)

omit [NeZero n] in
lemma sixth_order (hn : 64000000 ≤ n) :
    ∃ r : ℕ, 5 ≤ r ∧ 4096*r^6 ≤ n ∧ n < 4096*(r+1)^6 := by
  have he : ∃ k : ℕ, n < 4096*(k+1)^6 := by
    refine ⟨n,?_⟩
    have h : n+1 ≤ (n+1)^6 := Nat.le_self_pow (by decide : 6 ≠ 0) _
    omega
  let k := Nat.find he
  have hh : n < 4096*(k+1)^6 := Nat.find_spec he
  have hp : 5 ≤ k := by
    by_contra! h
    have ht := Nat.pow_le_pow_left (show k+1 ≤ 5 by omega) 6
    norm_num at ht
    omega
  have hsmall : ¬ n < 4096*(k-1+1)^6 := Nat.find_min he (show k-1 < k by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hsmall
  exact ⟨k,hp,le_of_not_gt hsmall,hh⟩

omit [NeZero n] in
private lemma sixth_log_scale (hr : 1 ≤ r) (hn : (n:ℝ) ≤ 16384*(r:ℝ)^6) (hn' : 0 < (n:ℝ)) :
    log n ≤ 8*duration r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := by linarith
  have h := Real.log_le_log hn' hn
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    show (16384:ℝ) = 2^14 by norm_num,Real.log_pow] at h
  norm_num at h
  have hl := (duration_bounds hr).1
  nlinarith [Real.log_le_sub_one_of_pos hr₀,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

omit [NeZero n] in
lemma sixth_radius_bounds (hr : 1 ≤ r) (hn : (n:ℝ) ≤ 16384*(r:ℝ)^6) (hn' : 0 < (n:ℝ))
    (hε : 0 < ε) :
    let a := min (ε/10) (exp (-2*duration r))
    exp (-(40+2*|log ε|)*n*duration r) ≤ (a/(256*n))^(2*n) ∧
    (2*a)^n ≤ exp (-(n:ℝ)*duration r) := by
  intro a
  let T := duration r
  have hT : 3 ≤ T := by
    have h : (1:ℝ) ≤ (r:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hr)
    exact le_trans (by linarith) (duration_bounds hr).1
  have ha : 0 < a := by unfold a; positivity
  have hN : log n ≤ 8*T := sixth_log_scale hr hn hn'
  have hl : -(|log ε|+9+2*T) ≤ log a := by
    have h₁ : -(|log ε|+9+2*T) ≤ log (ε/10) := by
      rw [log_div hε.ne' (by norm_num)]
      linarith [neg_le_abs (log ε),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    have h₂ : -(|log ε|+9+2*T) ≤ log (exp (-2*T)) := by
      rw [Real.log_exp]
      linarith [abs_nonneg (log ε)]
    unfold a
    rcases le_total (ε/10) (exp (-2*duration r)) with he|he
    · rw [min_eq_left he]; exact h₁
    · rw [min_eq_right he]; exact h₂
  constructor
  · have h : -(20+|log ε|)*T ≤ log (a/(256*n)) := by
      rw [Real.log_div ha.ne' (by positivity),Real.log_mul (by norm_num) hn'.ne',
        show (256:ℝ) = 2^8 by norm_num,Real.log_pow]
      norm_num
      nlinarith [abs_nonneg (log ε),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    apply (Real.le_log_iff_exp_le (by positivity)).mp
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact le_trans (by unfold T; apply le_of_eq; ring)
      (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(n:ℝ) by positivity))
  · have h : 2*a ≤ exp (-T) := by
      have h₁ : 2 ≤ exp T := by linarith [Real.add_one_le_exp T]
      apply (mul_le_mul h₁ (min_le_right _ _) ha.le (exp_pos T).le).trans
      rw [← Real.exp_add,Real.exp_le_exp]
      unfold T
      linarith
    have hu := pow_le_pow_left₀ (by positivity) h n
    rw [←Real.exp_nat_mul] at hu
    exact hu.trans_eq (by unfold T; congr 1; ring)



/-- For sufficiently large N the window includes N^(1/3)/8 and is bounded
above by N^(1/3). The same open set works for all total angles. Here the
initial lower bound is specifically on the real part of the first mode. -/
theorem prepared_modes (hn : 64000000 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (hlarge : 600 < ε*n) :
    ∃ (T : ℝ) (U : Set (Gas n)), 0 < T ∧ T^3 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 512*T^3 ∧
      IsOpen U ∧
      (∀ μ : Measure (Gas n), μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ) →
        ENNReal.ofReal (exp (-(40+2*|log ε|)*n*T)) ≤ μ (U ∩ level κ n) ∧
        μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-(n:ℝ)*T/2))) ∧
      ∀ p ∈ U, ε/3 < observable p 1 0 ∧ RotatedDamping hk ε T p := by
  obtain ⟨r,hr,hN,hu⟩ := sixth_order hn
  have hr₀ : 1 ≤ r := by omega
  have hN' : 4096*r^5 ≤ n :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr₀ (by decide : 5 ≤ 6))) hN
  obtain ⟨x,hx,hb⟩ := aligned_ball hr₀ hN' hk hε hε'
  let a := min (ε/10) (exp (-2*duration r))
  let V := cover '' ball x a
  let U := orbitBox x a ∩ {p | ε/3 < observable p 1 0}
  have hU : IsOpen U := (orbit_open x a).inter
    (isOpen_lt continuous_const (observable_cont 1 0))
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
  have ha : 0 < a := by unfold a; positivity
  have ha' : 2*a ≤ 1 := by
    have h : a ≤ ε/10 := min_le_left _ _
    linarith
  have hreal {p : Gas n} (hp : p ∈ V) : 17/50*ε ≤ observable p 1 0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    simpa only [observable_cover,Nat.cast_one] using! (hb q hq).1
  have hv : V ⊆ U := fun p hp => ⟨cover_in_orbit x a hp,by
    change ε/3 < observable p 1 0
    linarith [hreal hp]⟩
  have ht (γ : Angle) : V ⊆ tune γ ⁻¹' U := by
    intro p hp
    have hh : π/n < ε/150 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
      linarith [pi_lt_four]
    exact ⟨(orbit_invariant x a p _).mpr (hv hp).1,by
      change ε/3 < observable (tune γ p) 1 0
      linarith [hreal hp,(abs_le.mp (tune_mode γ p)).1]⟩
  refine ⟨duration r,U,duration_pos r,?_,?_,hU,?_,?_⟩
  · have h := (duration_bounds hr₀).2
    linarith [pow_le_pow_left₀ (duration_pos r).le h 3,show 0 ≤ (r:ℝ)^6 by positivity]
  · linarith [pow_le_pow_left₀ (by positivity) hl 3,show 0 ≤ (r:ℝ)^6 by positivity]
  · intro μ hμ
    have hs : ∀ᵐ p ∂μ, p ∈ level κ n := by
      rcases hμ with rfl|⟨γ,rfl⟩
      · exact shell_support hk (by omega)
      · exact (conditioned_support hk (by omega) γ).mono fun _ h => h.1
    have he : (U ∩ level κ n : Set (Gas n)) =ᵐ[μ] U := by
      filter_upwards [hs] with p hp
      exact and_iff_left hp
    rw [measure_congr he]
    constructor
    · have hV : shellLaw κ n V ≤ μ U := by
        rcases hμ with rfl|⟨γ,rfl⟩
        · exact measure_mono hv
        · rw [conditioned,Measure.map_apply (tune_meas γ) hU.measurableSet]
          exact measure_mono (ht γ)
      apply le_trans _ hV
      exact (ENNReal.ofReal_le_ofReal hlo).trans (shell_lower (by omega) hk hx ha (by linarith))
    · have ho : μ (orbitBox x a) = shellLaw κ n (orbitBox x a) := by
        rcases hμ with rfl|⟨γ,rfl⟩
        · rfl
        · exact conditioned_orbit κ γ x a
      apply le_trans (measure_mono (show U ⊆ orbitBox x a from inter_subset_left))
      rw [ho]
      exact orbit_upper hk (by omega) x ha ha' (min_le_right _ _) (by nlinarith)
  · rintro p ⟨⟨b,hb'⟩,hp⟩
    refine ⟨hp,rotated_of_damped (b := b) hk ?_⟩
    obtain ⟨q,hq,he⟩ := hb'
    rw [←he]
    simpa only [PhysicalDamping,physical_cover,observable_cover,Nat.cast_one,Nat.cast_ofNat,Damped]
      using (hb q hq).2

end Gases.RingGas
