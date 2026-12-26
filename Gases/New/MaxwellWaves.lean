module

public import Gases.New.MaxwellFreeMix

@[expose] public section
/-! Exact forced harmonics of the free law. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {ε : ℝ}

lemma wave_eval (x : ℝ) (k θ : ℝ) (hk : k=1 ∨ k=2) : wave k θ x = cos (k*x+θ) := by
  obtain ⟨hs,hc⟩ := trig_eq (arg_coe (x:Angle))
  change cos (k*arg x+θ) = _
  rcases hk with rfl|rfl <;> simp only [one_mul,cos_add,cos_two_mul,sin_two_mul,hs,hc]

lemma wave_i (k θ : ℝ) : Integrable (wave k θ) angular :=
  (integrable_const 1).mono' (wave_meas _ _).aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

lemma combine_first (h θ : ℝ) :
    (∫ x, cosine (x-(h:Angle))*wave 1 θ x ∂angular) = cos (h+θ)/2 := by
  have he (x : Angle) :
      cosine (x-(h:Angle))*wave 1 θ x = (wave 2 (θ-h) x + cos (h+θ))/2 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← AddCircle.coe_sub,cosine_coe,wave_eval _ _ _ (Or.inl rfl),
      wave_eval _ _ _ (Or.inr rfl),one_mul]
    have h₀ := polar_pair (x+θ) (x-h)
    rw [show x+θ+(x-h) = 2*x+(θ-h) by ring,show x+θ-(x-h)=h+θ by ring] at h₀
    linarith
  simp_rw [he]
  rw [integral_div,integral_add (wave_i _ _) (integrable_const _),
    wave_mean (Or.inr rfl),integral_const,probReal_univ,one_smul,zero_add]

lemma combine_second (h θ : ℝ) :
    (∫ x, cosine (x-(h:Angle))*wave 2 θ x ∂angular) = 0 := by
  let f (x : Angle) := cosine (x-(h:Angle))*wave 2 θ x
  have he (x : Angle) : f (x+(π:Angle)) = -f x := by
    unfold f
    rw [add_sub_right_comm,cosine_flip,neg_mul]
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← AddCircle.coe_add,wave_eval _ _ _ (Or.inr rfl),wave_eval _ _ _ (Or.inr rfl),
      show 2*(x+π)+θ = 2*x+θ + 2*π by ring,Real.cos_add_two_pi]
  have H := integral_add_right_eq_self (μ := angular) f (π:Angle)
  simp_rw [he,integral_neg] at H
  change (∫ x, f x ∂angular) = 0
  linarith

lemma angle_harmonic (T k θ v : ℝ) (hk : k=1 ∨ k=2) :
    (∫ x, shifted ε T (x,v) * wave k θ x ∂angular) =
      if k=1 then ε * (cos (T*v+θ)/2) else 0 := by
  have hi : Integrable (fun x => cosine (x-((T*v:ℝ):Angle))*wave k θ x) angular := by
    have hc : Continuous (fun x => cosine (x-((T*v:ℝ):Angle))) :=
      cosine_cont.comp (continuous_id.sub continuous_const)
    apply (integrable_const 1).mono' (hc.measurable.mul (wave_meas _ _)).aestronglyMeasurable
    exact ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cosine_le _)).trans (abs_cos_le_one _)
  simp only [shifted,density,add_mul,one_mul,mul_assoc]
  rw [integral_add (wave_i _ _) (hi.const_mul ε),integral_const_mul,wave_mean hk,zero_add]
  rcases hk with rfl|rfl
  · rw [combine_first,if_pos rfl]
  · rw [combine_second,if_neg (by norm_num : (2:ℝ) ≠ 1),mul_zero]

lemma gaussian_mode (T θ : ℝ) : (∫ v, cos (T*v+θ) ∂normal) = bell T * cos θ := by
  have he : (∫ v : ℝ, Complex.exp (((T*v+θ:ℝ):ℂ)*Complex.I) ∂normal) =
      (bell T:ℂ)*Complex.exp (θ*Complex.I) := by
    have H := charFun_gaussianReal (μ := 0) (v := 1) T
    rw [charFun_apply_real] at H
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,NNReal.coe_one,Complex.ofReal_one,
      one_mul,zero_sub] at H
    simp_rw [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul]
    rw [integral_mul_const,H]
    unfold bell
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  have hi : Integrable (fun v : ℝ => Complex.exp (((T*v+θ:ℝ):ℂ)*Complex.I)) normal :=
    (integrable_const 1).mono' (by fun_prop) (ae_of_all _ (by intro; rw [Complex.norm_exp_ofReal_mul_I]))
  have hr := integral_re hi
  rw [he] at hr
  simpa only [RCLike.re_eq_complex_re,Complex.exp_ofReal_mul_I_re,Complex.re_ofReal_mul] using! hr

lemma freeLaw_harmonic (he : |ε| ≤ 1) (T : ℝ) (k θ : ℝ) (hk : k=1 ∨ k=2) :
    (∫ p, wave k θ p.1 ∂freeLaw ε T) = if k=1 then ε/2 * bell T * cos θ else 0 := by
  have hi : Integrable (fun p : Particle => wave k θ p.1) equilibrium :=
    ((show MeasurePreserving Prod.fst equilibrium angular from measurePreserving_fst).integrable_comp
      (wave_i k θ).aestronglyMeasurable).mpr (wave_i k θ)
  rw [freeLaw_integral he,equilibrium,integral_prod_symm _ (shifted_int he T hi)]
  simp_rw [fun v => angle_harmonic (ε := ε) T k θ v hk]
  split
  · rw [integral_const_mul,integral_div,gaussian_mode];ring
  · simp
end Gases.RingGas.Maxwell
