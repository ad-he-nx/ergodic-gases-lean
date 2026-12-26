module

public import Gases.FiberTracks
public import Gases.FiberFuture

@[expose] public section
/-! Uniform initial length on a regularity block. The radius is chosen
so that the curve and its velocity remain inside the initial strict
cone neighborhood. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter MeasureTheory

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p x v : State} {d h ε α r b R₀ C c η : ℝ} {γ V : ℝ → State}

lemma signed_side (g : GeometricConclusions F Φ)
    (a : Narrow F Φ p h α ε r) (dir : d^2 = 1)
    (s : StableArc Φ x v d R₀ c C γ) (v₀ : ‖v‖ = 1) (reg : ArcRegular R₀ C γ V) (eq : V 0 = v)
    (hx : x ∈ closedBall p (r/2)) (hb : 0 < b) (hb' : b < R₀)
    (cb : C*b ≤ min η (min (r/2) (1/2)))
    (init : ∀ y w, ‖y-x‖ ≤ η → ‖w-v‖ ≤ η → qtime F Φ y w d h ≤ 0)
    (j : ℝ) (hj : |j| = 1) :
    LongSide F Φ p d h r b (α*(b/2)) (fun u => γ (j*u)) (fun u => j • V (j*u)) ∧
    Tracks Φ d b (fun u => γ (j*u)) := by
  let G (u : ℝ) := γ (j*u)
  let W (u : ℝ) := j • V (j*u)
  have ja (u : ℝ) : |j*u| = |u| := by rw [abs_mul,hj,one_mul]
  have sub (u) (hu : u ∈ Icc (0:ℝ) b) : |j*u| ≤ b := by rw [ja,abs_of_nonneg hu.1]; exact hu.2
  have inside (u) (hu : u ∈ Icc (0:ℝ) b) : |j*u| < R₀ := (sub u hu).trans_lt hb'
  have cg (u) (hu : u ∈ Icc (0:ℝ) b) : ‖G u - x‖ ≤ C*b := by
    have H := s.tracking (j*u) 0 (inside u hu).le (by simpa using! s.radius.le) 0 le_rfl
    simp only [mul_zero,g.flow.start,s.base,neg_zero,exp_zero,mul_one,sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left (sub u hu) s.constant.le)
  have cw (u) (hu : u ∈ Icc (0:ℝ) b) : ‖V (j*u) - v‖ ≤ C*b := by
    have H := reg.lip (j*u) 0 (inside u hu).le (by simpa using! s.radius.le)
    rw [eq,sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left (sub u hu) s.constant.le)
  have image (u) (hu : u ∈ Icc (0:ℝ) b) : G u ∈ closedBall p r := by
    rw [mem_closedBall,dist_eq_norm]
    rw [mem_closedBall,dist_eq_norm] at hx
    have a₀ := (cg u hu).trans (cb.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [norm_sub_le_norm_sub_add_norm_sub (G u) x p]
  have der (u) (hu : u ∈ Icc (0:ℝ) b) : HasDerivAt G (W u) u := by
    simpa only [G,W,Function.comp_def,mul_one] using!
      (reg.der _ (inside u hu).le).scomp u ((hasDerivAt_id' u).const_mul j)
  have cont : ContinuousOn W (Icc 0 b) :=
    (show ContinuousOn (fun _ : ℝ => j) (Icc 0 b) from continuousOn_const).smul ((reg.continuous s.constant).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun u hu => abs_le.mp (inside u hu).le))
  have ne (u) (hu : u ∈ Icc (0:ℝ) b) : W u ≠ 0 := by
    have a₀ := (cw u hu).trans (cb.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have e : V (j*u) ≠ 0 := by
      intro he
      rw [he,zero_sub,norm_neg,v₀] at a₀
      norm_num at a₀
    exact smul_ne_zero (abs_pos.mp (hj.symm ▸ zero_lt_one)) e
  have contact₀ (u) (hu : u ∈ Icc (0:ℝ) b) : contact F (G u) (W u) = 0 := by
    have E := s.tangent_contact g (inside u hu) (reg.der _ (inside u hu).le)
    change contactLin F (G u) (j • V (j*u)) = 0
    rw [map_smul,show contactLin F (G u) (V (j*u)) = 0 from E,smul_zero]
  have future (u) (hu : u ∈ Icc (0:ℝ) b) : qtime F Φ (G u) (W u) d h ≤ 0 := by
    have q := init (G u) (V (j*u)) ((cg u hu).trans (cb.trans (min_le_left _ _)))
      ((cw u hu).trans (cb.trans (min_le_left _ _)))
    have E : qtime F Φ (G u) (W u) d h = j^2 * qtime F Φ (G u) (V (j*u)) d h := by
      simp only [W,qtime_eq,liftT,map_smul,quadratic,J,R,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [E]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) q
  refine ⟨⟨hb,image,der,cont,ne,contact₀,future,?_⟩,?_⟩
  · have H : b/2 ≤ ‖G b - G 0‖ := by
      have A := s.lower (j*b) 0 (inside b (right_mem_Icc.mpr hb.le)).le
        (by simpa using! s.radius.le)
      simpa only [G,mul_zero,sub_zero,ja,abs_of_pos hb] using! A
    refine (mul_le_mul_of_nonneg_left H a.margin.1.le).trans ?_
    exact sideLength_displacement g hb.le der cont a.margin.1 (fun u hu =>
      (a.cone _ (image u hu) _ (ne u hu) _ dir (contact₀ u hu) (future u hu)).1.2.2.1.le)
  · refine ⟨c,C,0,s.rate,s.constant,fun u hu w hw z hz => ?_⟩
    have H := s.tracking _ _ (inside u hu).le (inside w hw).le z hz
    rwa [←mul_sub,ja] at H

theorem initial_pairs (g : GeometricConclusions F Φ)
    (a : Narrow F Φ p h α ε r) (dir : d^2 = 1)
    (hR : 0 < R₀) (c : ℝ) (hC : 0 < C) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ closedBall p (r/2), ArcStart F Φ d x R₀ c C →
      PushedPair F Φ p d h r L x := by
  obtain ⟨η,hη,init⟩ := a.initial_cone g dir
  let b := min (R₀/2) (min η (min (r/2) (1/2))/C)
  have hr := a.radius
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < R₀ := (min_le_left _ _).trans_lt (half_lt_self hR)
  have cb : C*b ≤ min η (min (r/2) (1/2)) := by
    rw [mul_comm]; exact (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨α*(b/2),mul_pos a.margin.1 (half_pos hb),fun x hx H => ?_⟩
  obtain ⟨v,γ,V,hv,cv,sv,s,A,e⟩ := H.data
  have hx' : x ∈ closedBall p r := closedBall_subset_closedBall (half_lt_self hr).le hx
  have both := signed_side g a dir s hv A e hx hb hb' cb (init x hx' v hv cv sv)
  obtain ⟨G,hG⟩ := both 1 (by simp)
  obtain ⟨D,hD⟩ := both (-1) (by simp)
  exact ⟨b,b,_,_,_,_,G,D,by simp [s.base],by simp [s.base],by simp,hG,hD⟩

end Gases.Surface
