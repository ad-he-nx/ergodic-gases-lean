module

public import Gases.FiberReturn

@[expose] public section
/-! A regular half-arc in a return ball and its weighted length. Truncation
uses the first contact with the boundary. This retains a uniform amount
of weighted length even if the original arc has become very long. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter MeasureTheory

def sideLength (F : ℝ → ℝ → ℝ) (d b : ℝ) (γ V : ℝ → State) :=
  ∫ u in (0:ℝ)..b, coneSpeed F d (γ u) (V u)

structure LongSide (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p : State)
    (d h r b L : ℝ) (γ V : ℝ → State) : Prop where
  stop : 0 < b
  image : ∀ u ∈ Icc (0:ℝ) b, γ u ∈ closedBall p r
  deriv : ∀ u ∈ Icc (0:ℝ) b, HasDerivAt γ (V u) u
  cont : ContinuousOn V (Icc 0 b)
  regular : ∀ u ∈ Icc (0:ℝ) b, V u ≠ 0
  contact_zero : ∀ u ∈ Icc (0:ℝ) b, contact F (γ u) (V u) = 0
  future : ∀ u ∈ Icc (0:ℝ) b, qtime F Φ (γ u) (V u) d h ≤ 0
  length : L ≤ sideLength F d b γ V

variable {F P : ℝ → ℝ → ℝ} {e t : ℝ} {Φ : ℝ → State → State}
  {p x y v w : State} {d h ε α r T b L : ℝ} {N : ℕ} {γ V : ℝ → State}

lemma trim_at_boundary (hb : 0 < b) (hr : 0 < r) (hc : ContinuousOn γ (Icc 0 b))
    (h₀ : γ 0 ∈ closedBall p (r/2)) :
    ∃ c ∈ Ioc (0:ℝ) b, (∀ u ∈ Icc (0:ℝ) c, γ u ∈ closedBall p r) ∧
      (c = b ∨ r/2 ≤ ‖γ c - γ 0‖) := by
  let f (u) := dist (γ u) p
  have H : ContinuousOn f (Icc 0 b) := continuous_dist.comp_continuousOn (hc.prodMk continuousOn_const)
  have init : f 0 < r := (mem_closedBall.mp h₀).trans_lt (half_lt_self hr)
  by_cases a : ∀ u ∈ Icc (0:ℝ) b, f u ≤ r
  · exact ⟨b,⟨hb,le_rfl⟩,fun u hu => mem_closedBall.mpr (a u hu),.inl rfl⟩
  push Not at a
  obtain ⟨u,hu,hu'⟩ := a
  let E := Icc (0:ℝ) b ∩ f ⁻¹' {r}
  have fe : IsCompact E := (isCompact_Icc.of_isClosed_subset
    (H.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left)
  have pick (z) (hz : z ∈ Icc (0:ℝ) b) (hf : r < f z) : ∃ c ∈ E, c ≤ z := by
    obtain ⟨c,hc,he⟩ := intermediate_value_Icc hz.1 (H.mono (Icc_subset_Icc_right hz.2))
      (show r ∈ Icc (f 0) (f z) from ⟨init.le,hf.le⟩)
    exact ⟨c,⟨⟨hc.1,hc.2.trans hz.2⟩,he⟩,hc.2⟩
  obtain ⟨c,hc,_⟩ := pick u hu hu'
  obtain ⟨z,hz,mini⟩ := fe.exists_isMinOn ⟨c,hc⟩ continuousOn_id
  have he : f z = r := hz.2
  have pos : 0 < z := hz.1.1.lt_of_ne (by rintro rfl; exact init.ne he)
  refine ⟨z,⟨pos,hz.1.2⟩,fun u hu => ?_,.inr ?_⟩
  · apply mem_closedBall.mpr
    by_contra! h
    obtain ⟨v,hv,huv⟩ := pick u ⟨hu.1,hu.2.trans hz.1.2⟩ h
    have e : z ≤ v := mini hv
    exact h.ne (show r = f u from by rw [le_antisymm hu.2 (e.trans huv),he])
  · rw [←dist_eq_norm]
    have h : dist (γ z) p = r := he
    linarith [dist_triangle (γ z) (γ 0) p,mem_closedBall.mp h₀]

lemma sideLength_displacement (g : GeometricConclusions F Φ) (hb : 0 ≤ b)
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

def pullArc (Φ : ℝ → State → State) (d T : ℝ) (w : State) (γ : ℝ → State) (u : ℝ) :=
  Φ (-(d*T)) (γ u) + w

def pullTangent (Φ : ℝ → State → State) (d T : ℝ) (γ V : ℝ → State) (u : ℝ) :=
  liftT Φ (γ u) (V u) (-(d*T))

theorem LongSide.pull (D : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (a : Narrow (metricLog P t e) Φ p h α ε r) (dir : d^2 = 1) (ht : 1 ≤ T)
    (hw : proj N w = 0) (s : LongSide (metricLog P t e) Φ p d h r b L γ V)
    (base : pullArc Φ d T w γ 0 ∈ closedBall p (r/2)) :
    ∃ c ∈ Ioc (0:ℝ) b, LongSide (metricLog P t e) Φ p d h r c
      (min (exp (h*h)*L) (α*(r/2))) (pullArc Φ d T w γ) (pullTangent Φ d T γ V) := by
  let F := metricLog P t e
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

end Gases.Surface
