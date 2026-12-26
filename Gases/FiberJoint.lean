module

public import Gases.Tangent

@[expose] public section
/-! Joint differentiability of a complete flow with continuous vector field
and differentiable time maps. The derivative in time is controlled locally
by the mean value theorem, uniformly in the initial point. -/
noncomputable section
namespace Gases.ODE
open Set Filter Topology Metric Asymptotics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {Φ : ℝ → E → E}

theorem TangentFlow.joint_diff (g : TangentFlow f Φ) (hf : Continuous f) :
    Differentiable ℝ (fun z : ℝ × E => Φ z.1 z.2) := by
  rintro ⟨t,x⟩
  let v := f (Φ t x)
  let A := fderiv ℝ (Φ t) x
  let L : (ℝ × E) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ E).smulRight v + A.comp (ContinuousLinearMap.snd ℝ ℝ E)
  refine HasFDerivAt.differentiableAt (f' := L) ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  have pos := half_pos hε
  have hc : ContinuousAt (fun z : ℝ × E => f (Φ z.1 z.2)) (t,x) :=
    (hf.comp g.joint).continuousAt
  obtain ⟨δ,hδ,ht⟩ := continuousAt_iff.mp hc _ pos
  obtain ⟨r,hr,hx⟩ := Metric.eventually_nhds_iff.mp (isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp (g.diff t x).hasFDerivAt) pos)
  refine Metric.eventually_nhds_iff.mpr ⟨min δ r,lt_min hδ hr,fun {u} hu => ?_⟩
  rw [dist_zero_right,lt_min_iff] at hu
  have hs : ‖Φ t (x+u.2) - Φ t x - A u.2‖ ≤ ε/2 * ‖u‖ :=
    (hx (y := u.2) (by rw [dist_zero_right]; exact (norm_snd_le u).trans_lt hu.2)).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le u) pos.le)
  let γ (s : ℝ) := Φ (t+s) (x+u.2) - s • v
  let γ' (s : ℝ) := f (Φ (t+s) (x+u.2)) - v
  have hγ (s : ℝ) : HasDerivAt γ (γ' s) s := by
    have d : HasDerivAt (fun a => Φ (t+a) (x+u.2)) (f (Φ (t+s) (x+u.2))) s := by
      simpa only [Function.comp_def,one_smul] using!
        (g.motion (x+u.2) (t+s)).scomp s ((hasDerivAt_id' s).const_add t)
    simpa only [γ,γ',one_smul] using! d.sub ((hasDerivAt_id' s).smul_const v)
  have bd (s : ℝ) (h : s ∈ ball 0 δ) : ‖γ' s‖ ≤ ε/2 := by
    rw [mem_ball,dist_zero_right] at h
    have hh : dist (t+s,x+u.2) (t,x) < δ := by
      rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,add_sub_cancel_left,add_sub_cancel_left]
      exact max_lt h ((norm_snd_le u).trans_lt hu.1)
    exact (by rw [← dist_eq_norm]; exact (ht hh).le :
      ‖f (Φ (t+s) (x+u.2)) - f (Φ t x)‖ ≤ ε/2)
  have hd : ‖γ u.1 - γ 0‖ ≤ ε/2 * ‖u‖ := by
    have H := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hγ s).hasDerivWithinAt) bd (mem_ball_self hδ)
      (show u.1 ∈ ball 0 δ by
        rw [mem_ball,dist_zero_right]; exact (norm_fst_le u).trans_lt hu.1)
    rw [sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left (norm_fst_le u) pos.le)
  change ‖Φ (t+u.1) (x+u.2) - Φ t x - (u.1 • v + A u.2)‖ ≤ ε * ‖u‖
  have eq : Φ (t+u.1) (x+u.2) - Φ t x - (u.1 • v + A u.2) =
      (γ u.1 - γ 0) + (Φ t (x+u.2) - Φ t x - A u.2) := by
    simp only [γ,add_zero,zero_smul,sub_zero]
    abel
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add hd hs).trans (by linarith))

end Gases.ODE
