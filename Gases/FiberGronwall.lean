module

public import Gases.Tangent

@[expose] public section
/-! Uniform first and second order estimates on time maps in a unit window. -/
noncomputable section
namespace Gases.ODE
open Set Filter Topology Metric Real
open scoped NNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {Φ : ℝ → E → E} {K L : ℝ≥0} {s : ℝ}

/-- The same Grönwall estimate applies forwards and backwards by
parametrizing the time segment from 0 to s by the unit interval. -/
lemma unit_gronwall {R D : ℝ → E} {δ ε : ℝ} (hε : 0 ≤ ε) (hs : |s| ≤ 1)
    (init : ‖R 0‖ ≤ δ) (hd : ∀ t, HasDerivAt R (D t) t)
    (hb : ∀ t, |t| ≤ 1 → ‖D t‖ ≤ K * ‖R t‖ + ε) :
    ‖R s‖ ≤ (δ + ε) * exp (K + 1) := by
  let G (t : ℝ) := R (t*s)
  let H (t : ℝ) := s • D (t*s)
  have der (t : ℝ) : HasDerivAt G (H t) t := by
    simpa only [G,H,Function.comp_def,one_mul] using!
      (hd (t*s)).scomp t ((hasDerivAt_id' t).mul_const s)
  have B (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖H t‖ ≤ (K+1)*‖G t‖ + ε := by
    have hu : |t*s| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_one₀ ht.2.le (abs_nonneg _) hs
    rw [show H t = s • D (t*s) from rfl,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans
      ((hb _ hu).trans (add_le_add_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)) _))
  have b := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t _ => (der t).continuousAt.continuousWithinAt)
    (fun t _ => (der t).hasDerivWithinAt)
    (show ‖G 0‖ ≤ δ from by simpa [G] using! init) B (1:ℝ) ⟨zero_le_one,le_rfl⟩
  have pos : 0 < (K:ℝ)+1 := by positivity
  simp only [G,one_mul,sub_zero,gronwallBound_of_K_ne_0 pos.ne',mul_one] at b
  rw [add_mul]
  refine b.trans (add_le_add_right ?_ _)
  have he : ε / (K + 1) ≤ ε := div_le_self hε (by simp)
  have en : 0 ≤ exp ((K:ℝ)+1) - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr pos.le)
  exact mul_le_mul he (sub_le_self _ zero_le_one) en hε

lemma CompleteFlow.unit_lip (g : CompleteFlow f Φ) (hl : LipschitzWith K f) (hs : |s| ≤ 1)
    (p q : E) : ‖Φ s p - Φ s q‖ ≤ exp (K+1) * ‖p-q‖ := by
  let R (t : ℝ) := Φ t p - Φ t q
  let D (t : ℝ) := f (Φ t p) - f (Φ t q)
  have init : ‖R 0‖ ≤ ‖p-q‖ := by simp [R,g.start]
  have hd (t) : HasDerivAt R (D t) t := (g.motion p t).sub (g.motion q t)
  have hb (t) (_ : |t| ≤ 1) : ‖D t‖ ≤ K * ‖R t‖ + 0 := by
    simpa only [D,R,dist_eq_norm,add_zero] using! hl.dist_le_mul (Φ t p) (Φ t q)
  simpa only [R,add_zero,mul_comm] using! unit_gronwall le_rfl hs init hd hb

lemma TangentFlow.unit_bound (g : TangentFlow f Φ) (hK : ∀ x, ‖fderiv ℝ f x‖ ≤ K)
    (hs : |s| ≤ 1) (p : E) : ‖fderiv ℝ (Φ s) p‖ ≤ exp (K+1) := by
  let R (t : ℝ) := fderiv ℝ (Φ t) p
  let D (t : ℝ) := (fderiv ℝ f (Φ t p)).comp (R t)
  have init : ‖R 0‖ ≤ 1 := by
    unfold R
    rw [show Φ 0 = id from funext g.start,fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  have hb (t) (_ : |t| ≤ 1) : ‖D t‖ ≤ K * ‖R t‖ + 0 := by
    rw [add_zero]
    exact ((fderiv ℝ f (Φ t p)).opNorm_comp_le (R t)).trans
      (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))
  simpa only [add_zero,one_mul] using! unit_gronwall le_rfl hs init (g.tangent p) hb

lemma TangentFlow.unit_jac_lip (g : TangentFlow f Φ)
    (hK : ∀ x, ‖fderiv ℝ f x‖ ≤ K) (hf : Differentiable ℝ f)
    (hL : LipschitzWith L (fderiv ℝ f)) (hs : |s| ≤ 1) (p q : E) :
    ‖fderiv ℝ (Φ s) p - fderiv ℝ (Φ s) q‖ ≤ L * exp (K+1)^3 * ‖p-q‖ := by
  let J (t : ℝ) (x : E) := fderiv ℝ (Φ t) x
  let A (t : ℝ) (x : E) := fderiv ℝ f (Φ t x)
  let R (t : ℝ) := J t p - J t q
  let D (t : ℝ) := (A t p).comp (J t p) - (A t q).comp (J t q)
  let M := exp ((K:ℝ)+1)
  have init : ‖R 0‖ ≤ 0 := by
    simp [R,J,show Φ 0 = id from funext g.start]
  have hd (t) : HasDerivAt R (D t) t := (g.tangent p t).sub (g.tangent q t)
  have hl := lipschitzWith_of_nnnorm_fderiv_le (C := K) hf hK
  have hb (t) (ht : |t| ≤ 1) : ‖D t‖ ≤ K * ‖R t‖ + L*M^2*‖p-q‖ := by
    have H : D t = (A t p).comp (R t) + (A t p - A t q).comp (J t q) := by
      unfold D R
      rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]
      abel
    rw [H]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((A t p).opNorm_comp_le (R t)).trans
        (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))
    · have hA : ‖A t p - A t q‖ ≤ L * (M * ‖p-q‖) := by
        rw [←dist_eq_norm]
        apply (hL.dist_le_mul _ _).trans
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (g.unit_lip hl ht p q) L.coe_nonneg
      refine ((A t p - A t q).opNorm_comp_le (J t q)).trans ?_
      refine (mul_le_mul hA (g.unit_bound hK ht q) (norm_nonneg _) (by unfold M; positivity)).trans_eq ?_
      unfold M
      ring
  refine (unit_gronwall (by unfold M; positivity) hs init hd hb).trans_eq ?_
  unfold M
  ring

end Gases.ODE
