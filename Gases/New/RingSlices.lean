module

public import Gases.New.RingCondition

@[expose] public section
/-! Rotationally saturated preparations and estimates uniform in the total
angle, including exceptional levels. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric
open scoped ENNReal
variable {n : ℕ} {a κ ε T : ℝ}

def orbitBox (x : State n) (a : ℝ) : Set (Gas n) :=
  {p | ∃ b : Angle, rotateGas b p ∈ cover '' ball x a}

lemma rotate_add (a b : Angle) (p : Gas n) :
    rotateGas a (rotateGas b p) = rotateGas (a+b) p := by
  simp [rotateGas,←add_assoc]
  rfl

lemma orbit_open (x : State n) (a : ℝ) : IsOpen (orbitBox x a) := by
  rw [orbitBox,setOf_exists]
  apply isOpen_iUnion
  intro b
  have hc : Continuous (rotateGas (n := n) b) :=
    by unfold rotateGas; exact (continuous_const.add continuous_fst).prodMk continuous_snd
  exact (cover_open _ isOpen_ball).preimage hc

lemma orbit_invariant (x : State n) (a : ℝ) (p : Gas n) (b : Angle) :
    rotateGas b p ∈ orbitBox x a ↔ p ∈ orbitBox x a := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c+b,by rwa [←rotate_add]⟩
  · rintro ⟨c,hc⟩
    exact ⟨c-b,by rwa [rotate_add,sub_add_cancel]⟩

lemma cover_in_orbit (x : State n) (a : ℝ) : cover '' ball x a ⊆ orbitBox x a := by
  intro p hp
  refine ⟨0,?_⟩
  rwa [show rotateGas 0 p = p by simp [rotateGas,show spin n 0 = 0 by rfl]]

lemma conditioned_orbit (κ : ℝ) (γ : Angle) (x : State n) (a : ℝ) :
    conditioned κ n γ (orbitBox x a) = shellLaw κ n (orbitBox x a) := by
  rw [conditioned,Measure.map_apply (tune_meas γ) (orbit_open x a).measurableSet]
  exact congrArg (shellLaw κ n) (Set.ext fun p => orbit_invariant _ _ _ _)

lemma orbit_arc {x : State n} {p : Gas n} (hp : p ∈ orbitBox x a) :
    ∃ r : ℝ, arc r a ⊆ {b | rotateGas b p ∈ Prod.fst ⁻¹' arcs x.1 (2*a)} := by
  obtain ⟨b,hb⟩ := hp
  obtain ⟨r,rfl⟩ : ∃ r : ℝ, (r : Angle) = b := QuotientAddGroup.mk_surjective b
  refine ⟨r,?_⟩
  rintro _ ⟨s,hs,rfl⟩ i _
  obtain ⟨v,hv,he⟩ := cover_pos_box x a hb i trivial
  rw [mem_ball,Real.dist_eq,abs_lt] at hs hv
  refine ⟨s-r+v,?_,?_⟩
  · rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hs.1,hs.2,hv.1,hv.2]
  · change (v : Angle) = (r : Angle) + p.1 i at he
    change ((s-r+v : ℝ) : Angle) = (s : Angle) + p.1 i
    rw [AddCircle.coe_add,AddCircle.coe_sub,he,← add_assoc,sub_add_cancel]

variable [NeZero n]

lemma orbit_bound (hk : Small κ) (hn : 3 ≤ n) (x : State n)
    (ha : 0 < a) (ha' : 2*a ≤ 1) :
    ENNReal.ofReal (a/π) * shellLaw κ n (orbitBox x a) ≤ ENNReal.ofReal ((4*a)^n) := by
  haveI := shell_probability hk n
  let U := orbitBox x a
  let B : Set (Gas n) := Prod.fst ⁻¹' arcs x.1 (2*a)
  let f := B.indicator (1 : Gas n → ℝ≥0∞)
  let ν := (AddCircle.haarAddCircle : Measure Angle)
  have hm : MeasurableSet B := measurable_fst (arcs_meas _ _)
  have hf : Measurable f := measurable_one.indicator hm
  have he (p : Gas n) : U.indicator (fun _ => ENNReal.ofReal (a/π)) p ≤
      ∫⁻ b, f (rotateGas b p) ∂ν := by
    by_cases hp : p ∈ U
    · obtain ⟨r,hr⟩ := orbit_arc hp
      rw [indicator_of_mem hp,←arc_measure r (by linarith : a ≤ 1),
        ←lintegral_indicator_one (arc_open r a).measurableSet]
      apply lintegral_mono
      intro b
      by_cases hb : b ∈ arc r a
      · change _ ≤ B.indicator _ _
        rw [indicator_of_mem hb,indicator_of_mem (show rotateGas b p ∈ B from hr hb)]
        exact le_rfl
      · rw [indicator_of_notMem hb]
        exact zero_le
    · rw [indicator_of_notMem hp]
      exact zero_le
  have hs : Measurable (Function.uncurry (fun (p : Gas n) b => f (rotateGas b p))) :=
    hf.comp (rotateGas_cont.measurable.comp measurable_swap)
  have h := lintegral_mono (μ := shellLaw κ n) he
  rw [lintegral_indicator_const (orbit_open x a).measurableSet,
    lintegral_lintegral_swap hs.aemeasurable] at h
  have h' (b : Angle) : (∫⁻ p, f (rotateGas b p) ∂shellLaw κ n) = positionsLaw κ n (arcs x.1 (2*a)) := by
    have H := rotate_invariant (n := n) hk b
    rw [←lintegral_map hf H.measurable,H.map_eq,lintegral_indicator_one hm]
    unfold B
    rw [←Measure.map_apply measurable_fst (arcs_meas _ _),shell_marginal]
  simp only [h',lintegral_const,measure_univ,mul_one] at h
  exact h.trans ((arcs_bounds hn hk x.1 (show 0<2*a by positivity) ha').2.trans_eq
    (by rw [show 2*(2*a)=4*a by ring]))


lemma orbit_upper (hk : Small κ) (hn : 6 ≤ n) (x : State n)
    (ha : 0 < a) (ha' : 2*a ≤ 1) (haT : a ≤ exp (-2*T)) (hT : 3 ≤ T) :
    shellLaw κ n (orbitBox x a) ≤ ENNReal.ofReal (exp (-(n:ℝ)*T/2)) := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
    (by positivity : 0<a/π)).ne' ENNReal.ofReal_ne_top).mp
  apply (orbit_bound hk (by omega) x ha ha').trans
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_mul (by norm_num) ha.ne',log_mul (by positivity) (exp_pos _).ne',
    log_div ha.ne' pi_pos.ne',log_exp]
  have h := Real.log_le_log ha haT
  rw [log_exp] at h
  have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)-1 by linarith)
  have hm := mul_le_mul_of_nonneg_left hT (show 0 ≤ 3*(n:ℝ)/2-2 by linarith)
  linarith [log_le_sub_one_of_pos pi_pos,pi_lt_four,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]

omit [NeZero n] in
lemma observable_rotate (p : Gas n) (r : ℝ) (k : ℕ) (θ : ℝ) :
    observable (rotateGas (r : Angle) p) k θ = observable p k (k*r+θ) := by
  obtain ⟨q,rfl⟩ := cover_onto p
  have he : rotateGas (r : Angle) (cover q) = cover (q + ((fun _ => r),0)) := by
    rw [add_comm,cover_add]
    simp [cover,rotateGas]
    rfl
  rw [he,observable_cover,observable_cover,mode,mode]
  apply congrArg ((n:ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_add,add_assoc]

def RotatedDamping (hk : Small κ) (ε T : ℝ) (p : Gas n) :=
  (∃ θ, ε/3 ≤ observable p 1 θ) ∧
  ∀ t ∈ Icc 0 T, ∀ θ φ,
    |observable (physical hk t p) 1 θ| + |observable (physical hk t p) 2 φ| ≤ 10*exp (-t)

lemma rotated_of_damped (hk : Small κ) {p : Gas n} {b : Angle}
    (h : PhysicalDamping hk ε T (rotateGas b p)) : RotatedDamping hk ε T p := by
  obtain ⟨r,rfl⟩ : ∃ r : ℝ, (r : Angle) = b := QuotientAddGroup.mk_surjective b
  refine ⟨⟨1*r+0,?_⟩,?_⟩
  · simpa only [observable_rotate,Nat.cast_one] using! h.1
  intro t ht θ φ
  have h₁ := h.2 t ht (θ-r)
  have h₂ := h.2 t ht (φ-2*r)
  rw [physical_rotate,observable_rotate,Nat.cast_one,one_mul,add_sub_cancel] at h₁
  rw [physical_rotate,observable_rotate,observable_rotate,Nat.cast_one,Nat.cast_ofNat,add_sub_cancel] at h₂
  linarith [abs_nonneg (observable (rotateGas (r : Angle) (physical hk t p)) 2 (θ-r)),
    abs_nonneg (observable (physical hk t p) 1 ((1:ℝ)*r+(φ-2*r)))]

/-- A single open set works on all total-angle fibers. Its conditional
probability on every fiber is exactly its unconditioned probability. -/
theorem conditional_damping (hn : 4096 ≤ n) (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ (T : ℝ) (U : Set (Gas n)), 0 < T ∧ T^5 ≤ (n:ℝ)^2 ∧
      (n:ℝ)^2 ≤ (131072:ℝ)^2*T^5 ∧ IsOpen U ∧
      ENNReal.ofReal (exp (-(40+2*|log ε|)*n*T)) ≤ shellLaw κ n U ∧
      shellLaw κ n U ≤ ENNReal.ofReal (exp (-(n:ℝ)*T/2)) ∧
      (∀ γ, conditioned κ n γ (U ∩ {p | p ∈ level κ n ∧ J p = γ}) = shellLaw κ n U) ∧
      ∀ p ∈ U, RotatedDamping hk ε T p := by
  obtain ⟨r,hr,hN,hu⟩ := choose_order hn
  obtain ⟨x,hx,hb⟩ := long_ball hr hN hk hε hε'
  let a := min (ε/10) (exp (-2*duration r))
  have hl := (duration_bounds hr).1
  have h₀ : 4096*(r:ℝ)^5 ≤ n := by exact_mod_cast hN
  have h₁ : (n:ℝ) < 4096*((r:ℝ)+1)^5 := by exact_mod_cast hu
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hR : (n:ℝ) ≤ 131072*(r:ℝ)^5 := by
    have h : ((r:ℝ)+1)^5 ≤ (2*(r:ℝ))^5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith
  have hlo := (radius_bounds hr hR (Nat.cast_pos.mpr (NeZero.pos n)) hε).1
  have ha : 0 < a := by unfold a; positivity
  have ha' : 2*a ≤ 1 := by
    have h : a ≤ ε/10 := min_le_left _ _
    linarith
  refine ⟨duration r,orbitBox x a,duration_pos r,?_,?_,orbit_open x a,?_,?_,?_,?_⟩
  · have h := (duration_bounds hr).2
    linarith [pow_le_pow_left₀ (by positivity) h₀ 2,pow_le_pow_left₀ (duration_pos r).le h 5,
      show 0 ≤ (r:ℝ)^10 by positivity]
  · have h : (r:ℝ)^2 ≤ duration r := by nlinarith
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2,pow_le_pow_left₀ (sq_nonneg _) h 5]
  · apply le_trans _ (measure_mono (cover_in_orbit x a))
    exact (ENNReal.ofReal_le_ofReal hlo).trans (shell_lower (by omega) hk hx ha (by linarith))
  · exact orbit_upper hk (by omega) x ha ha' (min_le_right _ _) (by nlinarith)
  · intro γ
    have he : (orbitBox x a ∩ {p | p ∈ level κ n ∧ J p = γ} : Set (Gas n)) =ᵐ[conditioned κ n γ]
        orbitBox x a := by
      filter_upwards [conditioned_support hk (show 2 ≤ n by omega) γ] with p h
      exact and_iff_left h
    rw [measure_congr he,conditioned_orbit]
  · rintro p ⟨b,hb'⟩
    apply rotated_of_damped (b := b) hk
    obtain ⟨q,hq,he⟩ := hb'
    rw [←he]
    simpa only [PhysicalDamping,physical_cover,observable_cover,Nat.cast_one,Nat.cast_ofNat,Damped]
      using hb q hq

end Gases.RingGas
