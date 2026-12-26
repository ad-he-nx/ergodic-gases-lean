module

public import Gases.Lift

@[expose] public section
/-! Fréchet differentiability in the initial point. A Picard iteration in
the space of linear maps gives a candidate derivative. A uniform quadratic
remainder follows by the mean value theorem on a short time interval. -/
noncomputable section
namespace Gases.ODE
open Set Filter Topology Metric Asymptotics
open scoped NNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {Φ : ℝ → E → E} {K L : ℝ≥0} {r : ℝ}

lemma taylor_bound (hf : Differentiable ℝ f) (hl : LipschitzWith L (fderiv ℝ f)) (x u : E) :
    ‖f (x+u) - f x - fderiv ℝ f x u‖ ≤ L * ‖u‖^2 := by
  have B (z) (hz : z ∈ closedBall x ‖u‖) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ L * ‖u‖ := by
    rw [← dist_eq_norm]
    exact (hl.dist_le_mul z x).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (by positivity))
  have a := (convex_closedBall x ‖u‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf z) B (mem_closedBall_self (norm_nonneg u)) (y := x+u) (by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left])
  simpa only [add_sub_cancel_left,mul_assoc,pow_two] using! a

lemma error_bound {R D : ℝ → E} {c : ℝ} (hr : 0 < r) (hk : 2*K*r ≤ 1) (hc : 0 ≤ c)
    (h₀ : R 0 = 0) (hd : ∀ t ∈ Icc (-r) r, HasDerivAt R (D t) t)
    (hb : ∀ t ∈ Icc (-r) r, ‖D t‖ ≤ K * ‖R t‖ + c) :
    ∀ t ∈ Icc (-r) r, ‖R t‖ ≤ 2*r*c := by
  have z : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  have h : ContinuousOn (fun s => ‖R s‖) (Icc (-r) r) :=
    fun s hs => (hd s hs).continuousAt.norm.continuousWithinAt
  obtain ⟨m,hm,maxi⟩ := isCompact_Icc.exists_isMaxOn ⟨0,z⟩ h
  have b (s : ℝ) (hs : s ∈ Icc (-r) r) : ‖D s‖ ≤ K * ‖R m‖ + c :=
    (hb s hs).trans (by gcongr; exact maxi hs)
  have he := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt) b z hm
  rw [h₀,sub_zero,sub_zero,Real.norm_eq_abs] at he
  have x := he.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hm) (by positivity))
  intro s hs
  refine (show ‖R s‖ ≤ ‖R m‖ from maxi hs).trans ?_
  linarith only [x,mul_le_mul_of_nonneg_right hk (norm_nonneg (R m))]

lemma linearization [CompleteSpace E] (g : CompleteFlow f Φ)
    (hc : Continuous (fderiv ℝ f)) (bound : ∀ x, ‖fderiv ℝ f x‖ ≤ K)
    (hr : 0 < r) (hk : 2*K*r ≤ 1) (x : E) :
    ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Ioo (-r) r, HasDerivAt J ((fderiv ℝ f (Φ t x)).comp (J t)) t := by
  let I := ContinuousLinearMap.id ℝ E
  let A (t : ℝ) := fderiv ℝ f (Φ t x)
  let v (t : ℝ) (M : E →L[ℝ] E) := (A t).comp M
  let z : Icc (-r) r := ⟨0,neg_nonpos.mpr hr.le,hr.le⟩
  have pic : IsPicardLindelof v z I 1 0 (2*K) K := by
    constructor
    · intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro M _ N _
      unfold v
      rw [dist_eq_norm,dist_eq_norm,← ContinuousLinearMap.comp_sub]
      exact ((A t).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _))
    · intro M _
      have ht : Continuous A := hc.comp (g.joint.comp (continuous_id.prodMk continuous_const))
      exact (ht.clm_comp continuous_const).continuousOn
    · intro t _ M hm
      have m : ‖M‖ ≤ 2 := by
        have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        have hMI : ‖M-I‖ ≤ 1 := by simpa [dist_eq_norm] using! mem_closedBall.mp hm
        linarith [norm_sub_norm_le M I]
      rw [NNReal.coe_mul,NNReal.coe_ofNat,mul_comm]
      exact ((A t).opNorm_comp_le M).trans (mul_le_mul (bound _) m (norm_nonneg _) (by positivity))
    · simpa [z] using! hk
  obtain ⟨J,hJ,h⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨J,hJ,fun t ht =>
    (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

lemma derivative_window (g : CompleteFlow f Φ)
    (hf : Differentiable ℝ f) (hK : LipschitzWith K f) (hL : LipschitzWith L (fderiv ℝ f))
    (hr : 0 < r) (hk : 2*K*r ≤ 1) (x : E)
    {J : ℝ → E →L[ℝ] E} (h₀ : J 0 = ContinuousLinearMap.id ℝ E)
    (hd : ∀ t ∈ Icc (-r) r, HasDerivAt J ((fderiv ℝ f (Φ t x)).comp (J t)) t) :
    ∀ t ∈ Icc (-r) r, HasFDerivAt (Φ t) (J t) x := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn J (Icc (-r) r) from
      fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  intro t ht
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id one_lt_two)
  apply isBigO_iff.mpr
  refine ⟨2*r*(L*M^2),Eventually.of_forall fun u => ?_⟩
  let R (s : ℝ) := Φ s (x+u) - Φ s x - J s u
  let D (s : ℝ) := f (Φ s (x+u)) - f (Φ s x) - fderiv ℝ f (Φ s x) (J s u)
  have init : R 0 = 0 := by simp [R,g.start,h₀]
  have dr (s : ℝ) (hs : s ∈ Icc (-r) r) : HasDerivAt R (D s) s :=
    ((g.motion _ s).sub (g.motion _ s)).sub
      ((ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt _ (hd s hs))
  have b (s : ℝ) (hs : s ∈ Icc (-r) r) :
      ‖D s‖ ≤ K * ‖R s‖ + L * (M * ‖u‖)^2 := by
    let y := Φ s x
    let z := Φ s (x+u)
    let w := J s u
    have hu : ‖w‖ ≤ M * ‖u‖ :=
      ((J s).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _))
    have h := hK.dist_le_mul z (y+w)
    rw [dist_eq_norm,dist_eq_norm,← sub_sub] at h
    have he : D s = (f z - f (y+w)) + (f (y+w) - f y - fderiv ℝ f y w) := by
      change f z - f y - fderiv ℝ f y w = _
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add h ((taylor_bound hf hL y w).trans
      (by gcongr)))
  have a := error_bound hr hk (by positivity) init dr b t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact a.trans_eq (by ring)
end Gases.ODE
