module

public import Gases.AdaptFiberWindow
public import Gases.AdaptFiberStart
public import Gases.AdaptFiberFrame
public import Gases.FiberIteration

@[expose] public section
/-! Long transverse arcs by repeated returns to a compact block in the
selected open section. Unchanged side and tracking data allow the same
physical parametrization and deck symmetries. -/
noncomputable section
namespace Gases.Adaptive
open Surface Set Real Pole ODE Topology Metric Filter MeasureTheory
variable [Mask]
set_option linter.unusedSectionVars false

section
variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p x y v w : State} {d h ε α r T b L : ℝ} {N : ℕ} {γ V : ℝ → State}

lemma sideLength_displacement (g : Geo F Φ) (hb : 0 ≤ b)
    (der : ∀ u ∈ Icc (0:ℝ) b, HasDerivAt γ (V u) u) (c : ContinuousOn V (Icc 0 b))
    (ha : 0 < α) (hα : ∀ u ∈ Icc (0:ℝ) b, α * ‖V u‖ ≤ coneSpeed F d (γ u) (V u)) :
    α * ‖γ b - γ 0‖ ≤ sideLength F d b γ V := by
  have cv : ContinuousOn γ (Icc 0 b) := fun u hu => (der u hu).continuousAt.continuousWithinAt
  have cs : ContinuousOn (fun u => coneSpeed F d (γ u) (V u)) (Icc 0 b) :=
    (coneSpeed_cont g d).comp_continuousOn (cv.prodMk c)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := γ) (f' := V) (by rwa [uIcc_of_le hb]) (c.intervalIntegrable_of_Icc hb)
  rw [←eq,sideLength]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hb) ha.le).trans ?_
  rw [←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hb
    ((continuousOn_const.mul c.norm).intervalIntegrable_of_Icc hb) (cs.intervalIntegrable_of_Icc hb) hα

theorem LongSide.pull (D : General.Symmetric F) (g : Geo F Φ)
    (a : Narrow F Φ p h α ε r) (dir : d^2 = 1) (ht : 1 ≤ T)
    (hw : proj N w = 0) (s : LongSide F Φ p d h r b L γ V)
    (base : pullArc Φ d T w γ 0 ∈ closedBall p (r/2)) :
    ∃ c ∈ Ioc (0:ℝ) b, LongSide F Φ p d h r c
      (min (exp (h*h)*L) (α*(r/2))) (pullArc Φ d T w γ) (pullTangent Φ d T γ V) := by
  let ζ := pullArc Φ d T w γ
  let U := pullTangent Φ d T γ V
  have hc : ContinuousOn γ (Icc 0 b) := fun u hu => (s.deriv u hu).continuousAt.continuousWithinAt
  have hd (u) (hu : u ∈ Icc (0:ℝ) b) : HasDerivAt ζ (U u) u :=
    ((g.flow.diff _ _).hasFDerivAt.comp_hasDerivAt _ (s.deriv u hu)).add_const _
  have hz : ContinuousOn ζ (Icc 0 b) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hu : ContinuousOn U (Icc 0 b) :=
    ((continuous_jacobian g _).comp_continuousOn hc).clm_apply s.cont
  obtain ⟨c,hc',hc₀,hc₁⟩ := trim_at_boundary s.stop a.radius hz base
  have sub : Icc (0:ℝ) c ⊆ Icc (0:ℝ) b := Icc_subset_Icc_right hc'.2
  have H (u) (h : u ∈ Icc (0:ℝ) c) := a.pull_vector D g dir ht hw (s.image u (sub h))
    (s.regular u (sub h)) (s.contact_zero u (sub h)) (s.future u (sub h)) (hc₀ u h)
  refine ⟨c,hc',hc'.1,hc₀,fun u h => hd u (sub h),hu.mono sub,
    fun u h => (H u h).1,fun u h => (H u h).2.1,fun u h => (H u h).2.2.1,?_⟩
  rcases hc₁ with rfl|long
  · have c₁ := (coneSpeed_cont g d).comp_continuousOn (hc.prodMk s.cont)
    have c₂ := (coneSpeed_cont g d).comp_continuousOn (hz.prodMk hu)
    refine (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left s.length (exp_pos _).le).trans ?_)
    unfold sideLength
    rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on s.stop.le
      ((continuousOn_const.mul c₁).intervalIntegrable_of_Icc s.stop.le)
      (c₂.intervalIntegrable_of_Icc s.stop.le) (fun u h => (H u h).2.2.2)
  · refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left long a.margin.1.le).trans ?_)
    exact sideLength_displacement g hc'.1.le (fun u h => hd u (sub h))
      (hu.mono sub) a.margin.1 (fun u h => (a.cone _ (hc₀ u h) _ (H u h).1 d
        dir (H u h).2.1 (H u h).2.2.1).1.2.2.1.le)


end

section
variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p x y v w : State} {d h ε α r T b b' L C c : ℝ} {N : ℕ} {γ V : ℝ → State}

lemma Tracks.pull (g : Geo F Φ) (a : Tracks Φ d b γ)
    (h : b' ≤ b) (T : ℝ) (hw : proj N w = 0) :
    Tracks Φ d b' (pullArc Φ d T w γ) := by
  obtain ⟨c,C,t,hc,hC,H⟩ := a
  refine ⟨c,C*exp (c*T),t+T,hc,by positivity,fun u hu v hv s hs => ?_⟩
  have E (u) : Φ (d*s) (pullArc Φ d T w γ u) = Φ (d*(s-T)) (γ u) + w := by
    have H := (deck_transport g hw (d*T) (γ u) 0).1
    rw [show d*s = d*(s-T)+d*T by ring,←g.flow.action]
    change Φ _ (Φ (d*T) (Φ (-(d*T)) (γ u) + w)) = _
    rw [H]
    exact g.flow.period (v:=w) (fun y => g.periods.compatible (by rw [proj_add N,hw,add_zero])) _ _
  rw [E,E,add_sub_add_right_eq_sub]
  refine (H u (Icc_subset_Icc_right h hu) v (Icc_subset_Icc_right h hv) (s-T)
    (by linarith)).trans_eq ?_
  rw [mul_assoc C (exp (c*T)),← exp_add,show c*T + -(c*s) = -(c*(s-T)) by ring]

lemma StableArc.tangent_tracking (g : Geo F Φ)
    (a : StableArc Φ x v d r c C γ) {u : ℝ} (hu : |u| < r)
    (hd : HasDerivAt γ w u) (s : ℝ) (hs : 0 ≤ s) :
    ‖liftT Φ (γ u) w (d*s)‖ ≤ C * exp (-(c*s)) := by
  have H := (g.flow.diff (d*s) (γ u)).hasFDerivAt.comp_hasDerivAt _ hd
  unfold liftT
  rw [←H.deriv]
  apply norm_deriv_le_of_lip' (mul_pos a.constant (exp_pos _)).le
  filter_upwards [Ioo_mem_nhds (abs_lt.mp hu).1 (abs_lt.mp hu).2] with z hz
  rw [Real.norm_eq_abs]
  exact a.tracking z u (abs_lt.mpr hz).le hu.le s hs

lemma StableArc.tangent_contact (g : Geo F Φ)
    (a : StableArc Φ x v d r c C γ) {u : ℝ} (hu : |u| < r)
    (hd : HasDerivAt γ w u) : contact F (γ u) w = 0 := by
  obtain ⟨K,hK,b,_⟩ := frame_functional_bound g
  by_contra hn
  let A := |contact F (γ u) w|
  have hA : 0 < A := abs_pos.mpr hn
  have hc := a.rate
  have hC := a.constant
  have hk : 0 < K := zero_lt_one.trans_le hK
  let s := K*C/A/c
  have hs : 0 ≤ s := by unfold s; positivity
  have H : A ≤ K * (C * exp (-(c*s))) := by
    unfold A
    rw [←g.invariant (γ u) w (d*s)]
    exact (b _ _).trans (mul_le_mul_of_nonneg_left (StableArc.tangent_tracking g a hu hd s hs) hk.le)
  rw [exp_neg,←mul_assoc,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at H
  have eq : c*s = K*C/A := mul_div_cancel₀ _ hc.ne'
  have e := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*s)) hA.le).trans H
  rw [eq,mul_add,mul_div_cancel₀ _ hA.ne',mul_one] at e
  linarith


end

section
variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p x v : State} {d h ε α r : ℝ}

lemma qtime_joint (g : Geo F Φ) (d s : ℝ) :
    Continuous (fun z : State × State => qtime F Φ z.1 z.2 d s) := by
  simp only [qtime_eq,liftT]
  exact continuous_const.mul (g.frame.2.comp
    (((g.flow.diff _).continuous.comp continuous_fst).prodMk
      (((continuous_jacobian g _).comp continuous_fst).clm_apply continuous_snd)))

theorem openStays_closed (g : Geo F Φ) (d : ℝ) :
    IsClosed {z : State × State | OpenStays F Φ z.1 z.2 d} := by
  simp only [OpenStays,imp_iff_not_or,not_lt,not_le]
  rw [show {z : State × State | ∀ s, s < 0 ∨
      0 ≤ orbitU F Φ z.1 d s ∨ qtime F Φ z.1 z.2 d s ≤ 0} =
      ⋂ s : ℝ, {z : State × State | s < 0 ∨
      0 ≤ orbitU F Φ z.1 d s ∨ qtime F Φ z.1 z.2 d s ≤ 0} by ext; simp]
  exact isClosed_iInter fun s => isClosed_const.union
    ((isClosed_le continuous_const (g.continuous.comp
      ((g.flow.diff (d*s)).continuous.comp continuous_fst))).union
        (isClosed_le (qtime_joint g d s) continuous_const))

lemma tangent_add_time (g : Geo F Φ) (x v : State) (s t : ℝ) :
    liftT Φ (Φ t x) (liftT Φ x v t) s = liftT Φ x v (s+t) := by
  unfold liftT
  rw [←ContinuousLinearMap.comp_apply,←fderiv_comp _ (g.flow.diff _ _) (g.flow.diff _ _)]
  rw [show Φ s ∘ Φ t = Φ (s+t) from funext (g.flow.action s t)]

lemma strict_window_end (g : Geo F Φ) (dir : d^2 = 1)
    (hh : 0 ≤ h) (hh' : orbitU F Φ x d h < 0)
    (hv : v ≠ 0) (hc : contact F x v = 0) (a : OpenStays F Φ x v d) :
    qtime F Φ x v d h < 0 := by
  let y := Φ (d*h) x
  let w := liftT Φ x v (d*h)
  have hw : w ≠ 0 := by
    intro e
    have H := g.flow.undo x v (d*h)
    unfold w liftT at e
    rw [e,map_zero] at H
    exact hv H.symm
  have H : Continuous (orbitU F Φ x d) := g.continuous.comp
    (g.flow.joint.comp ((continuous_const.mul continuous_id).prodMk continuous_const))
  have near := (H.continuousAt (x := h)).eventually (gt_mem_nhds hh')
  obtain ⟨s,hs,hh₁⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=h) (s:=Ioi h))).exists
  have h₁ : 0 < s-h := sub_pos.mpr hh₁
  have eq : d*(s-h) + d*h = d*s := by ring
  have ho : Φ (d*(s-h)) y ∈ zone F := by
    unfold y
    rw [g.flow.action,eq]
    exact hs
  have q : qtime F Φ y w d (s-h) ≤ 0 := by
    unfold y w
    rw [qtime_eq,tangent_add_time g,g.flow.action,eq,←qtime_eq]
    exact a s (hh.trans (le_of_lt hh₁)) hs
  rw [qtime_eq]
  exact cone_strict g hh' h₁ dir ho hw ((g.invariant x v _).trans hc) q

theorem Narrow.initial_cone (g : Geo F Φ) (a : Narrow F Φ p h α ε r)
    (dir : d^2 = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ closedBall p r, ∀ v : State, ‖v‖ = 1 →
      contact F x v = 0 → OpenStays F Φ x v d →
      ∀ y w, ‖y-x‖ ≤ η → ‖w-v‖ ≤ η → qtime F Φ y w d h ≤ 0 := by
  let B := (closedBall p r ×ˢ sphere (0:State) 1) ∩
    ({z : State × State | contact F z.1 z.2 = 0} ∩ {z | OpenStays F Φ z.1 z.2 d})
  have c : IsCompact B :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).inter_right
      ((isClosed_eq g.frame.1 continuous_const).inter (openStays_closed g d))
  let U := {z : State × State | qtime F Φ z.1 z.2 d h < 0}
  have o : IsOpen U := isOpen_lt (qtime_joint g d h) continuous_const
  have sub : B ⊆ U := by
    rintro ⟨x,v⟩ ⟨⟨hx,hv⟩,cv,qv⟩
    have H := (a.window x hx d dir h ⟨a.width.1.le,le_rfl⟩).trans_lt (neg_neg_of_pos a.width.1)
    have hn : v ≠ 0 := norm_ne_zero_iff.mp ((show ‖v‖ = 1 by simpa using! hv).trans_ne one_ne_zero)
    exact strict_window_end g dir a.width.1.le H hn cv qv
  obtain ⟨η,hη,h⟩ := c.exists_cthickening_subset_open o sub
  refine ⟨η,hη,fun x hx v hv cv qv y w hy hw => ?_⟩
  have hb : (x,v) ∈ B := ⟨⟨hx,by simpa using! hv⟩,cv,qv⟩
  have he : dist (y,w) (x,v) ≤ η := by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_le hy hw
  exact le_of_lt (h (mem_cthickening_of_dist_le _ _ _ _ hb he))


end

section
variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p x v : State} {d h ε α r b R₀ C c η : ℝ} {γ V : ℝ → State}

lemma signed_side (g : Geo F Φ)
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
    (continuousOn_const (c := j)).smul ((reg.continuous s.constant).comp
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
    have E := StableArc.tangent_contact g s (inside u hu) (reg.der _ (inside u hu).le)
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

theorem initial_pairs (g : Geo F Φ)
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


end

section
variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p x y : State} {d h ε α r T L C c R₀ : ℝ} {N : ℕ}

lemma PushedPair.pull (D : General.Symmetric F) (g : Geo F Φ)
    (a : Narrow F Φ p h α ε r) (dir : d^2 = 1) (ht : 1 ≤ T)
    (hx : x ∈ closedBall p (r/2)) (hy : proj N (Φ (d*T) x) = proj N y)
    (s : PushedPair F Φ p d h r L y) :
    PushedPair F Φ p d h r (min (exp (h*h)*L) (α*(r/2))) x := by
  let w := x - Φ (-(d*T)) y
  have eq : Φ (-(d*T)) y + w = x := add_sub_cancel _ _
  have E : proj N (Φ (-(d*T)) y) = proj N x := by
    rw [←proj_flow g.periods g.flow.toCompleteFlow,←hy,proj_flow g.periods g.flow.toCompleteFlow,
      g.flow.action,neg_add_cancel,g.flow.start]
  have hw : proj N w = 0 := by
    have H := proj_add N (Φ (-(d*T)) y) w
    rw [eq,E] at H
    exact add_left_cancel (H.symm.trans (add_zero _).symm)
  obtain ⟨b,c,γ,V,δ,W,A,B,hγ,hδ,o,h₁,h₂⟩ := s
  have e₁ : pullArc Φ d T w γ 0 = x := by rw [pullArc,hγ,eq]
  have e₂ : pullArc Φ d T w δ 0 = x := by rw [pullArc,hδ,eq]
  obtain ⟨b',hb',A'⟩ := LongSide.pull D g a dir ht hw A (e₁.symm ▸ hx)
  obtain ⟨c',hc',B'⟩ := LongSide.pull D g a dir ht hw B (e₂.symm ▸ hx)
  refine ⟨b',c',_,_,_,_,A',B',e₁,e₂,?_,Tracks.pull g h₁ hb'.2 T hw,Tracks.pull g h₂ hc'.2 T hw⟩
  simp only [pullTangent,hγ,hδ,o,liftT,map_neg]

lemma pull_back_chain (D : General.Symmetric F) (g : Geo F Φ)
    (a : Narrow F Φ p h α ε r) (dir : d^2 = 1)
    (n : ℕ) (x : ℕ → State) (near : ∀ i ≤ n, x i ∈ closedBall p (r/2))
    (steps : ∀ i < n, ∃ T : ℝ, 1 ≤ T ∧ proj N (Φ (d*T) (x i)) = proj N (x (i+1)))
    (s : PushedPair F Φ p d h r L (x n)) :
    PushedPair F Φ p d h r
      (min (exp (h*h)^n * L) (α*(r/2))) (x 0) := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,one_mul]
    exact s.mono (min_le_left _ _)
  | succ n ih =>
    obtain ⟨T,ht,eq⟩ := steps 0 (Nat.zero_lt_succ _)
    have H := ih (fun i => x (i+1)) (fun i hi => near _ (Nat.succ_le_succ hi))
      (fun i hi => steps _ (Nat.succ_lt_succ hi)) s
    have hu : 1 ≤ exp (h*h) := one_le_exp_iff.mpr (mul_self_nonneg _)
    have Q := PushedPair.pull D g a dir ht (near 0 (Nat.zero_le _)) eq H
    refine Q.mono ?_
    have hb : 0 ≤ α*(r/2) := mul_nonneg a.margin.1.le (half_pos a.radius).le
    rw [mul_min_of_nonneg _ _ (exp_pos _).le,pow_succ',mul_assoc]
    exact le_min (le_min (min_le_left _ _)
      ((min_le_right _ _).trans (le_mul_of_one_le_left hb hu))) (min_le_right _ _)

theorem uniform_pushed_pairs (D : General.Symmetric F) (g : Geo F Φ)
    (a : Narrow F Φ p h α ε r) (dir : d^2 = 1)
    (hR : 0 < R₀) (_hc : 0 < c) (hC : 0 < C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x : ℕ → State,
      (∀ i ≤ n, x i ∈ closedBall p (r/2)) →
      (∀ i < n, ∃ T : ℝ, 1 ≤ T ∧ proj N (Φ (d*T) (x i)) = proj N (x (i+1))) →
      ArcStart F Φ d (x n) R₀ c C →
      PushedPair F Φ p d h r (α*(r/2)) (x 0) := by
  obtain ⟨L,hL,init⟩ := initial_pairs g a dir hR c hC
  have hh : 1 < exp (h*h) := one_lt_exp_iff.mpr (mul_pos a.width.1 a.width.1)
  obtain ⟨n₀,hn₀⟩ := pow_unbounded_of_one_lt (α*(r/2)/L) hh
  refine ⟨n₀,fun n hn x near steps s => ?_⟩
  have H := pull_back_chain D g a dir n x near steps (init _ (near n le_rfl) s)
  have he : α*(r/2) ≤ exp (h*h)^n * L :=
    (div_le_iff₀ hL).mp (hn₀.le.trans (pow_le_pow_right₀ hh.le hn))
  rwa [min_eq_right he] at H


end

end Gases.Adaptive
