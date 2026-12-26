module

public import Gases.New.MaxwellLaw

@[expose] public section
/-! Half-turn cancellation for the physical freely streaming law. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {ε T : ℝ} (F : Probe)

def corr (F : Probe) (T v : ℝ) :=
  ∫ x, cosine (x-((T*v:ℝ):Angle))*F.eval (x,v) ∂angular

lemma corr_i (T v : ℝ) :
    Integrable (fun x => cosine (x-((T*v:ℝ):Angle))*F.eval (x,v)) angular :=
  ang_i ((cosine_cont.comp (continuous_id.sub continuous_const)).mul
    (F.cont.comp (continuous_id.prodMk continuous_const)))

lemma corr_bdd (T v : ℝ) : |corr F T v| ≤ 4 := by
  let g (x : Angle) := cosine (x-((T*v:ℝ):Angle))
  have hg : Continuous g := cosine_cont.comp (continuous_id.sub continuous_const)
  have he : ∫ x, g x ∂angular = 0 := by
    simp only [g,sub_eq_add_neg,integral_add_right_eq_self,cosine_zero]
  have h : corr F T v = ∫ x, g x * (F.eval (x,v)-F.eval (0,v)) ∂angular := by
    simp_rw [mul_sub]
    rw [integral_sub (show Integrable (fun x => g x * F.eval (x,v)) angular from corr_i F T v)
        ((ang_i hg).mul_const _),integral_mul_const,he,zero_mul,sub_zero]
    rfl
  rw [h]
  apply ang_mean
  intro x
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (cosine_le _)).trans
  apply (F.lip _ _).trans
  simpa only [cost,dist_self,add_zero] using! (angle_bound x 0).trans Real.pi_lt_four.le

lemma corr_cont (T : ℝ) : Continuous (corr F T) := by
  have he (v : ℝ) : corr F T v = ∫ x, cosine x * stream F T v x ∂angular := by
    rw [corr,← integral_add_right_eq_self (μ := angular)
      (fun x => cosine (x-((T*v:ℝ):Angle))*F.eval (x,v)) ((T*v:ℝ):Angle)]
    simp [stream]
  have hi (v : ℝ) : Integrable (fun x => cosine x * stream F T v x) angular :=
    ang_i (cosine_cont.mul (stream_cont F T v))
  refine (LipschitzWith.of_dist_le_mul (K := ⟨|T|+1,by positivity⟩) ?_).continuous
  intro v w
  rw [Real.dist_eq,Real.dist_eq,he,he,← integral_sub (hi _) (hi _)]
  apply ang_mean
  intro x
  rw [← mul_sub,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (cosine_le _)).trans
  apply (F.lip _ _).trans
  simp only [cost,NNReal.coe_mk]
  rw [dist_add_left,dist_eq_norm,← AddCircle.coe_sub,Real.dist_eq,← mul_sub]
  change _ ≤ (|T|+1) * |v-w|
  linarith [show ‖((T*(v-w):ℝ):Angle)‖ ≤ |T| * |v-w| by rw [← abs_mul]; exact short _]

lemma corr_flip (v : ℝ) {a : ℝ} (ha : T*a = π) :
    |corr F T v + corr F T (v+a)| ≤ |a| := by
  unfold corr
  rw [← integral_add (corr_i F _ _) (corr_i F _ _)]
  apply ang_mean
  intro x
  rw [mul_add,ha,AddCircle.coe_add,← sub_sub,sub_eq_add_neg _ (π:Angle),shift_neg,
    cosine_flip,neg_mul,← sub_eq_add_neg,← mul_sub,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (cosine_le _)).trans
  apply (F.lip _ _).trans
  simp [cost]

lemma corr_mix (ht : 0 ≤ T) :
    |∫ v, corr F T v ∂normal| ≤ 136/(1+T) := by
  by_cases h : 1 ≤ T
  · have ht' : 0 < T := by linarith
    have ha : 0 < π/T := by positivity
    have ha' : π/T ≤ 4 := (div_le_iff₀ ht').mpr (by linarith [Real.pi_lt_four])
    apply (shift_cancel (corr_cont F T) (corr_bdd F T) ha.le ha'
      (fun x => by simpa only [abs_of_pos ha] using! corr_flip F x (mul_div_cancel₀ π ht'.ne'))).trans
    field_simp
    nlinarith [Real.pi_lt_four]
  have H := norm_integral_le_of_norm_le_const (μ := normal) (f := corr F T) (C := 4)
    (ae_of_all _ (by simpa using! corr_bdd F T))
  simp only [Real.norm_eq_abs,probReal_univ,mul_one] at H
  exact H.trans ((le_div_iff₀ (by positivity)).mpr (by linarith))

lemma freeLaw_mix (he : 0 < ε) (he' : ε ≤ 1/2) (ht : 0 ≤ T) (F : Probe) :
    |(∫ p, F.eval p ∂freeLaw ε T) - target F| ≤ 136*ε/(1+T) := by
  have hu : |ε| ≤ 1 := by rw [abs_of_pos he];linarith
  have hi := shifted_int hu T (eval_i F)
  have h : (∫ p, F.eval p ∂freeLaw ε T) - target F = ε * ∫ v, corr F T v ∂normal := by
    rw [freeLaw_integral hu,target,← integral_sub hi (eval_i F),equilibrium,
      integral_prod_symm _ (show Integrable (fun p => shifted ε T p * F.eval p - F.eval p) equilibrium from hi.sub (eval_i F)),← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun v => ?_
    simp only [corr]
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [shifted,density];ring
  rw [h,abs_mul,abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left (corr_mix F ht) he.le).trans_eq (by ring)
end Gases.RingGas.Maxwell
