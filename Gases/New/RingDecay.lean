module

public import Gases.New.RingRound
public import Gases.New.RingTorus
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
/-! A direct finite-particle result. No scattering or probabilistic hypothesis
is needed. The time scale for this construction is a fourth root of N. We prove
damping of the first two spatial modes, not convergence in Wasserstein distance. -/
noncomputable section
namespace Gases.RingGas
open Real Set Metric
variable {n m : ℕ} [NeZero n] {κ ε b : ℝ} {z : State n}

omit [NeZero n] in
lemma mode_raw (z : State n) (k s θ : ℝ) :
    mode (free z s).1 k θ = (n:ℝ)⁻¹ * raw z k s θ := by
  simp only [free,mode,raw,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

lemma first_profile (hz : Beam z n (fun s => n*(ε/2)*cos (s/b)^m)) (t θ : ℝ) :
    mode (free z t).1 1 θ = ε/2*cos (t/b)^m*cos θ := by
  rw [mode_raw,hz.one]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

omit [NeZero n] in
lemma second_profile {E : ℝ} {A : ℝ → ℝ} (hz : Beam z E A) (t θ : ℝ) :
    mode (free z t).1 2 θ = 0 := by rw [mode_raw,hz.two,mul_zero]

lemma terminal_profile (hm : 1 ≤ m) (hb : 0 < b)
    (hz : Beam z n (fun s => n*(ε/2)*cos (s/b)^m)) (κ : ℝ) :
    free z (π/2*b) ∈ shell κ n := by
  have he (θ : ℝ) : mode (free z (π/2*b)).1 1 θ = 0 := by
    rw [first_profile hz,mul_div_cancel_right₀ _ hb.ne',cos_pi_div_two,zero_pow (by omega : m ≠ 0)]
    ring
  rw [shell_iff]
  refine ⟨hz.mom,?_⟩
  simp only [available,contrast,power,he,second_profile hz]
  change (∑ i, z.2 i ^ 2) = _
  rw [hz.sq]
  ring

lemma profile_estimate (hε : 0 < ε) (hb : 0 < b) (hb' : b^2 ≤ 2*m)
    (hz : Beam z n (fun s => n*(ε/2)*cos (s/b)^m)) :
    ∀ t ∈ Icc 0 (π/2*b), ∀ θ, |mode (free z t).1 1 θ| ≤ 2*ε*exp (-t) := by
  intro t ht θ
  obtain ⟨h0,h1⟩ := gaussian_envelope hb hb' ht
  rw [first_profile hz,abs_mul,abs_of_nonneg (mul_nonneg (by positivity) h0)]
  apply (mul_le_of_le_one_right (mul_nonneg (by positivity) h0) (abs_cos_le_one _)).trans
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε/2)).trans_eq (by ring)

/-- Real projections of both spatial harmonics in every phase. This is equivalent
up to a factor of two to controlling the sum of their complex moduli. -/
def Damped (hk : Small κ) (ε T : ℝ) (p : State n) :=
  ε/3 ≤ mode p.1 1 0 ∧
  ∀ t ∈ Icc 0 T, ∀ θ,
    |mode (flow hk t p).1 1 θ| + |mode (flow hk t p).1 2 θ| ≤ 5 * exp (-t)

theorem damped_ball (hm : 1 ≤ m) (hn : 128*m^2 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ (T : ℝ) (p : State n), 0 < T ∧ (m:ℝ) ≤ T^2 ∧ p ∈ shell κ n ∧
      ∀ q ∈ ball p (min (ε/10) (exp (-2*T))), Damped hk ε T q := by
  obtain ⟨b,hb,hb₀,hb₁,z,hz⟩ := profile hm hn hε hε'
  let T := π/2*b
  have ht : 0 < T := by unfold T; positivity
  have hl : (m:ℝ) ≤ T^2 := by
    have hp : (3:ℝ)/2*b ≤ T := mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_gt_three]) hb.le
    nlinarith [pow_le_pow_left₀ (by positivity) hp 2]
  let p := startFrom hk z T
  have he : p ∈ shell κ n := terminal_in_shell hk (terminal_profile hm hb hz κ)
  have hc := free_mode_criterion hk ht.le (by positivity : 0 ≤ 2*ε)
    (profile_estimate hε hb hb₁ hz) (fun s _ θ => second_profile hz s θ)
  have hp : ‖p-z‖ ≤ 2*κ*(2*ε) := by
    simpa [p] using! hc.1 0 ⟨le_rfl,ht.le⟩
  have hz0 : mode z.1 1 0 = ε/2 := by simpa using! first_profile hz 0 0
  have hp' : |mode p.1 1 0 - ε/2| ≤ 2*κ*(2*ε) := by
    rw [← hz0]; simpa using! (mode_error (p := p) (q := z) 1 0).trans
      (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  refine ⟨T,p,ht,hl,he,?_⟩
  intro q hq
  rw [mem_ball,dist_eq_norm,lt_min_iff] at hq
  constructor
  · have hq' := mode_error (p := q) (q := p) 1 0
    rw [abs_one,one_mul] at hq'
    nlinarith [(abs_le.mp hq').1,(abs_le.mp hp').1,hq.1,
      mul_le_mul_of_nonneg_right hk.2 hε.le]
  intro t h θ
  exact ((hc.2 q hq.2.le t h).2 θ).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hk.2 hε.le])
      (exp_pos _).le)

lemma choose_steps {n : ℕ} (hn : 128 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ 128*m^2 ≤ n ∧ n ≤ 512*m^2 := by
  let m := Nat.sqrt (n/128)
  have hm : 1 ≤ m := Nat.le_sqrt'.mpr (by omega)
  have h₁ : m^2 ≤ n/128 := Nat.sqrt_le' _
  have h₂ : n/128 < (m+1)^2 := Nat.lt_succ_sqrt' _
  have h₃ : (m+1)^2 ≤ 4*m^2 := by nlinarith
  exact ⟨m,hm,by omega,by omega⟩

/-- All sizes N ≥ 128, not just a subsequence. The time bound N ≤ 512 T⁴
says the window extends to at least (N/512)^(1/4) in scaled time. -/
theorem polynomial_damping (hn : 128 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ (T : ℝ) (p : State n), 0 < T ∧ (n:ℝ) ≤ 512*T^4 ∧ p ∈ shell κ n ∧
      ∀ q ∈ ball p (min (ε/10) (exp (-2*T))), Damped hk ε T q := by
  obtain ⟨m,hm,h₁,h₂⟩ := choose_steps hn
  obtain ⟨T,p,ht,hl,he,hp⟩ := damped_ball hm h₁ hk hε hε'
  have hu : (n:ℝ) ≤ 512*(m:ℝ)^2 := by exact_mod_cast h₂
  exact ⟨T,p,ht,by nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2],he,hp⟩

def observable (p : Gas n) (k : ℕ) (θ : ℝ) := mode (lift p.1) k θ

omit [NeZero n] in
lemma observable_cover (p : State n) (k : ℕ) (θ : ℝ) :
    observable (cover p) k θ = mode p.1 k θ := by
  have h (i : Fin n) : cos (k * lift (wrap p.1) i + θ) = cos (k * p.1 i + θ) := by
    apply (trig_eq _).2
    rw [← nsmul_eq_mul,← nsmul_eq_mul,AddCircle.coe_add,AddCircle.coe_add,
      AddCircle.coe_nsmul,AddCircle.coe_nsmul]
    rw [show (lift (wrap p.1) i : Angle) = wrap (lift (wrap p.1)) i from rfl,wrap_lift]
    rfl
  simp only [observable,cover,mode,h]

def PhysicalDamping (hk : Small κ) (ε T : ℝ) (p : Gas n) :=
  ε/3 ≤ observable p 1 0 ∧
  ∀ t ∈ Icc 0 T, ∀ θ,
    |observable (physical hk t p) 1 θ| + |observable (physical hk t p) 2 θ| ≤ 5*exp (-t)

theorem physical_damping (hn : 128 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ (T : ℝ) (U : Set (Gas n)), 0 < T ∧ (n:ℝ) ≤ 512*T^4 ∧
      IsOpen U ∧ (U ∩ level κ n).Nonempty ∧ ∀ p ∈ U, PhysicalDamping hk ε T p := by
  obtain ⟨T,p,hT,hl,he,hp⟩ := polynomial_damping hn hk hε hε'
  let r := min (ε/10) (exp (-2*T))
  refine ⟨T,cover '' ball p r,hT,hl,cover_open _ isOpen_ball,
    ⟨cover p,mem_image_of_mem _ (mem_ball_self (by unfold r; positivity)),(level_cover_iff p).mpr he⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  simpa only [PhysicalDamping,physical_cover,observable_cover,Nat.cast_one,Nat.cast_ofNat,Damped]
    using hp q hq

end Gases.RingGas
