module

public import Gases.StableCone

@[expose] public section
/-! The contact frame has a uniform condition number on the periodic
cover. Bounds are first taken on a compact box times the unit sphere,
then transported by deck translations and homogeneity. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric

variable {P F : ℝ → ℝ → ℝ} {e t : ℝ} {Φ : ℝ → State → State}

def contactLin (F : ℝ → ℝ → ℝ) (p : State) : State →L[ℝ] ℝ where
  toFun := contact F p
  map_add' u v := by simp only [contact,Prod.fst_add,Prod.snd_add]; ring
  map_smul' a v := by simp only [contact,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; ring
  cont := by unfold contact; fun_prop

def jLin (F : ℝ → ℝ → ℝ) (p : State) : State →L[ℝ] ℝ where
  toFun := J F p
  map_add' u v := by simp only [J,Prod.fst_add,Prod.snd_add]; ring
  map_smul' a v := by simp only [J,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; ring
  cont := by unfold J; fun_prop

def rLin (F : ℝ → ℝ → ℝ) (p : State) : State →L[ℝ] ℝ where
  toFun := R F p
  map_add' u v := by simp only [R,Prod.fst_add,Prod.snd_add]; ring
  map_smul' a v := by simp only [R,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; ring
  cont := by unfold R; fun_prop

lemma frame_ext {x u v : State} (hc : contact F x u = contact F x v)
    (hj : J F x u = J F x v) (hr : R F x u = R F x v) : u = v := by
  by_contra hn
  have eq {A : State →L[ℝ] ℝ} (h : A u = A v) : A (u-v) = 0 := by rw [map_sub,h,sub_self]
  exact (nonzero_frame F x (sub_ne_zero.mpr hn) (eq (A := contactLin F x) hc)).elim
    (fun h => h (eq (A := jLin F x) hj)) (fun h => h (eq (A := rLin F x) hr))

def frameSize (F : ℝ → ℝ → ℝ) (p u : State) : ℝ :=
  contact F p u ^ 2 + (J F p u ^ 2 + R F p u ^ 2)

lemma frameSize_scale (F : ℝ → ℝ → ℝ) (p u : State) (a : ℝ) :
    frameSize F p (a • u) = a^2 * frameSize F p u := by
  change contactLin F p _ ^2 + (jLin F p _ ^2 + rLin F p _ ^2) =
    a^2 * (contactLin F p _ ^2 + (jLin F p _ ^2 + rLin F p _ ^2))
  rw [map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

lemma frameSize_pos (F : ℝ → ℝ → ℝ) (p u : State) (hu : u ≠ 0) : 0 < frameSize F p u := by
  unfold frameSize
  by_cases a : contact F p u = 0
  · rcases nonzero_frame F p hu a with h|h <;> positivity
  · positivity

lemma frameSize_cont (h : Smooth₂ F) :
    Continuous (fun z : State × State => frameSize F z.1 z.2) := by
  have f : Continuous (fun z : State × State => scale F z.1) :=
    continuous_exp.comp ((show Continuous (asMap F) from h.continuous).comp continuous_fst.fst)
  have x : Continuous (fun z : State × State => X F z.1) :=
    (show Continuous (asMap (gradX F)) from (smooth_X h).continuous).comp continuous_fst.fst
  have y : Continuous (fun z : State × State => Y F z.1) :=
    (show Continuous (asMap (gradY F)) from (smooth_Y h).continuous).comp continuous_fst.fst
  unfold frameSize contact J R
  fun_prop

lemma frameSize_bounds (h : Smooth₂ F)
    (d : ∀ u, Deck (fun z : State => (contact F z u,J F z u,R F z u))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x v : State, ‖v‖^2 ≤ K * frameSize F x v ∧
      frameSize F x v ≤ K * ‖v‖^2 := by
  let B := ((Icc 0 (2*π) ×ˢ Icc 0 (2*π)) ×ˢ Icc 0 (2*π)) ×ˢ sphere (0:State) 1
  let f (z : State × State) := frameSize F z.1 z.2
  have hc : ContinuousOn f B := (frameSize_cont h).continuousOn
  have c : IsCompact B :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod (isCompact_sphere _ _)
  have he : B.Nonempty := by
    have h₀ : (0:ℝ) ∈ Icc 0 (2*π) := ⟨le_rfl,by positivity⟩
    exact ⟨(0,(0,1)),⟨⟨h₀,h₀⟩,h₀⟩,by simp [Prod.norm_def]⟩
  obtain ⟨a,ha,lo⟩ := c.exists_isMinOn he hc
  obtain ⟨b,_,hi⟩ := c.exists_isMaxOn he hc
  have hp : 0 < f a := frameSize_pos F _ _ (by
    have e : ‖a.2‖ = 1 := by simpa [mem_sphere] using! ha.2
    exact norm_ne_zero_iff.mp (e.trans_ne one_ne_zero))
  let K := max 1 (max (f a)⁻¹ (f b))
  have hlo : (f a)⁻¹ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hhi : f b ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hk : 1 ≤ K := le_max_left _ _
  have unit (x u : State) (hu : ‖u‖ = 1) :
      1 ≤ K * frameSize F x u ∧ frameSize F x u ≤ K := by
    obtain ⟨z,hz,eq⟩ := (d u).representative x
    have hm : (z,u) ∈ B := ⟨hz,by simpa [mem_sphere] using! hu⟩
    have es : frameSize F x u = f (z,u) := by
      obtain ⟨c,j,r⟩ := (show contact F z u = contact F x u ∧ J F z u = J F x u ∧
        R F z u = R F x u from by simpa only [Prod.mk.injEq] using! eq)
      simp only [f,frameSize,c,j,r]
    rw [es]
    exact ⟨(inv_mul_cancel₀ hp.ne').symm.le.trans (mul_le_mul hlo (lo hm) hp.le
      (zero_le_one.trans hk)), (hi hm).trans hhi⟩
  refine ⟨K,hk,fun x v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,frameSize,contact,J,R]
  let u := ‖v‖⁻¹ • v
  have nv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,nv]
  have eq : frameSize F x v = ‖v‖^2 * frameSize F x u := by
    rw [← frameSize_scale,show ‖v‖ • u = v from smul_inv_smul₀ nv v]
  obtain ⟨a,b⟩ := unit x u hu
  rw [eq,mul_left_comm K,mul_comm K (‖v‖^2)]
  exact ⟨le_mul_of_one_le_right (sq_nonneg _) a,mul_le_mul_of_nonneg_left b (sq_nonneg _)⟩

theorem frame_comparison (d : Data P t e) :
    let F := metricLog P t e
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x v : State, contact F x v = 0 →
      ‖v‖^2 ≤ K * ((J F x v)^2 + (R F x v)^2) ∧
      (J F x v)^2 + (R F x v)^2 ≤ K * ‖v‖^2 := by
  obtain ⟨K,hk,h⟩ := frameSize_bounds (log_smooth d) (frame_deck d)
  refine ⟨K,hk,fun x v a => ?_⟩
  simpa only [frameSize,a,zero_pow (by decide : 2 ≠ 0),zero_add] using! h x v

lemma frame_functional_bound (g : GeometricConclusions F Φ) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ x u, |contact F x u| ≤ K * ‖u‖) ∧
      ∀ x u v, |area F x u v| ≤ K * ‖u‖ * ‖v‖ := by
  obtain ⟨K,hk,h⟩ := frameSize_bounds g.smooth g.equivariant
  have hp : 0 ≤ K := zero_le_one.trans hk
  have comp (x u) : (J F x u)^2 + (R F x u)^2 ≤ K * ‖u‖^2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (h x u).2
  refine ⟨K,hk,fun x u => ?_,fun x u v => ?_⟩
  · have h₀ : (contact F x u)^2 ≤ K * ‖u‖^2 :=
      (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (h x u).2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs,mul_pow]
    exact h₀.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by decide : 2 ≠ 0)) (sq_nonneg _))
  · have sq : (area F x u v)^2 ≤
        ((J F x u)^2 + (R F x u)^2)*((J F x v)^2 + (R F x v)^2) := by
      unfold area
      nlinarith only [sq_nonneg (J F x u * J F x v + R F x u * R F x v)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs]
    exact (sq.trans (mul_le_mul (comp x u) (comp x v) (by positivity)
      (by positivity))).trans_eq (by ring)

end Gases.Surface
