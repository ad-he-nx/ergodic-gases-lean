module

public import Gases.Jacobian

@[expose] public section
/-! The derivative of the complete flow solves the linearized ODE for
all times. The flow identity propagates the local derivative. -/
noncomputable section
namespace Gases.ODE
open Set Filter Topology Metric
open scoped NNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {Φ : ℝ → E → E}

structure TangentFlow (f : E → E) (Φ : ℝ → E → E)  : Prop extends CompleteFlow f Φ where
  diff : ∀ t, Differentiable ℝ (Φ t)
  tangent : ∀ x t, HasDerivAt (fun u => fderiv ℝ (Φ u) x)
    ((fderiv ℝ f (Φ t x)).comp (fderiv ℝ (Φ t) x)) t

lemma propagate (g : CompleteFlow f Φ) {r : ℝ} (hr : 0 < r)
    (localD : ∀ t, |t| < r → Differentiable ℝ (Φ t)) :
    ∀ t, Differentiable ℝ (Φ t) := by
  let S := {t | Differentiable ℝ (Φ t)}
  have add (s t : ℝ) (hs : s ∈ S) (ht : dist t s < r) : t ∈ S := by
    have d := (localD (t-s) ht).comp (show Differentiable ℝ (Φ s) from hs)
    simpa only [Function.comp_def,g.action,sub_add_cancel] using! d
  have hc : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp ?_,?_⟩
    · exact isOpen_iff.mpr (fun x hx =>
        ⟨r,hr,fun y hy hy' => hx (add y x hy' (by rwa [dist_comm]))⟩)
    · exact isOpen_iff.mpr fun x hx => ⟨r,hr,fun y hy => add x y hx hy⟩
  have eq := hc.eq_univ ⟨0,localD 0 (by simpa using! hr)⟩
  exact fun t => show t ∈ S from eq.symm ▸ (mem_univ t)

lemma DerivativeAtZero (g : CompleteFlow f Φ)
    (df : ∀ t, Differentiable ℝ (Φ t))
    (h : ∀ x, HasDerivAt (fun s => fderiv ℝ (Φ s) x) (fderiv ℝ f x) 0) :
    TangentFlow f Φ := by
  refine ⟨g,df,?_⟩
  intro x t
  have a : HasDerivAt (fun s => fderiv ℝ (Φ (s-t)) (Φ t x))
      (fderiv ℝ f (Φ t x)) t := by
    have e : HasDerivAt (fun s => fderiv ℝ (Φ s) (Φ t x)) (fderiv ℝ f (Φ t x)) (t-t) :=
      sub_self t ▸ h (Φ t x)
    simpa using! e.scomp t (h := fun s : ℝ => s-t) ((hasDerivAt_id' t).sub_const t)
  have he (s : ℝ) : (fderiv ℝ (Φ (s-t)) (Φ t x)).comp (fderiv ℝ (Φ t) x) =
      fderiv ℝ (Φ s) x := by
    rw [← fderiv_comp x (df _ _) (df t x)]
    simp only [Function.comp_def,g.action,sub_add_cancel]
  have d := a.clm_comp (hasDerivAt_const t (fderiv ℝ (Φ t) x))
  simpa only [he,ContinuousLinearMap.comp_zero,add_zero] using! d

theorem tangent_exists [CompleteSpace E] (g : CompleteFlow f Φ) (hf : Differentiable ℝ f)
    {K L : ℝ≥0} (bound : ∀ x, ‖fderiv ℝ f x‖ ≤ K)
    (hl : LipschitzWith L (fderiv ℝ f)) : TangentFlow f Φ := by
  let r := 1/(2*((K:ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  have hk : 2*K*r ≤ 1 := by unfold r; field_simp; linarith
  have hK := lipschitzWith_of_nnnorm_fderiv_le (C := K) hf bound
  choose J ini der using linearization g hl.continuous bound hr hk
  have ht (x : E) (s : ℝ) (hs : |s| < r) : HasFDerivAt (Φ s) (J x s) x := by
    let a := (|s|+r)/2
    have ha : |s| < a := by unfold a; linarith
    have ar : a < r := by unfold a; linarith
    have ka : 2*K*a ≤ 1 := (mul_le_mul_of_nonneg_left ar.le (by positivity)).trans hk
    exact derivative_window g hf hK hl ((abs_nonneg _).trans_lt ha) ka x (ini x)
      (fun z hz => der x z ⟨(neg_lt_neg ar).trans_le hz.1,hz.2.trans_lt ar⟩) s (abs_le.mp ha.le)
  apply DerivativeAtZero g (propagate g hr (fun s hs x => (ht x s hs).differentiableAt))
  intro x
  have h := der x 0 ⟨neg_lt_zero.mpr hr,hr⟩
  rw [g.start,ini,ContinuousLinearMap.comp_id] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with s hs using (ht x s (abs_lt.mpr hs)).fderiv

lemma TangentFlow.eval {u : E} (g : TangentFlow f Φ) (x : E) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (Φ s) x u)
      (fderiv ℝ f (Φ t x) (fderiv ℝ (Φ t) x u)) t :=
  (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt _ (g.tangent x t)

lemma TangentFlow.undo (g : TangentFlow f Φ) (x u : E) (t : ℝ) :
    fderiv ℝ (Φ (-t)) (Φ t x) (fderiv ℝ (Φ t) x u) = u := by
  rw [← ContinuousLinearMap.comp_apply,← fderiv_comp x (g.diff _ _) (g.diff _ _)]
  simp only [Function.comp_def,g.action,neg_add_cancel,g.start]
  rw [fderiv_id']
  rfl

end Gases.ODE
namespace Gases.Surface
open ODE
open scoped ContDiff

theorem tangent_flow {f : State → State} {Φ : ℝ → State → State}
    (d : Deck f) (h : ContDiff ℝ ∞ f) (g : CompleteFlow f Φ) : TangentFlow f Φ := by
  obtain ⟨K,b⟩ := d.diff.bounded (h.continuous_fderiv (by simp))
  have h' := h.fderiv_right (m := ∞) (by simp)
  have dd : Deck (fderiv ℝ (fderiv ℝ f)) :=
    ⟨shift_df d.diff.x,shift_df d.diff.y,shift_df d.diff.dir⟩
  obtain ⟨L,bl⟩ := dd.bounded (h'.continuous_fderiv (by simp))
  exact tangent_exists g (h.differentiable (by simp)) b
    (lipschitzWith_of_nnnorm_fderiv_le (C := L) (h'.differentiable (by simp)) bl)

end Gases.Surface
