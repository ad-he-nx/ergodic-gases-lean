module

public import Gases.New.RingShell
public import Gases.New.RingTail
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
/-! Exponential moments of each real projection of either empirical
harmonic under independent uniform angles. -/
noncomputable section
namespace Gases.RingGas.Concentration
open Real Set MeasureTheory Filter
open scoped ENNReal

variable {n : ℕ} {k : ℝ}

def arg (u : Angle) := (AddCircle.measurableEquivIco (2*π) 0 u).1

lemma arg_meas : Measurable arg :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable

lemma arg_coe (u : Angle) : (arg u : Angle) = u :=
  (AddCircle.measurableEquivIco (2*π) 0).symm_apply_apply u

def phaseTest (k θ t : ℝ) (u : Angle) := exp (t*cos (k*arg u + θ))

lemma phaseTest_int (k θ t : ℝ) :
    Integrable (phaseTest k θ t) (AddCircle.haarAddCircle : Measure Angle) := by
  have hm : Measurable (phaseTest k θ t) :=
    (measurable_const.mul ((measurable_const.mul arg_meas).add_const θ).cos).exp
  refine (integrable_const (exp |t|)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs,phaseTest,abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

lemma phaseTest_shift (hk : k = 1 ∨ k = 2) (θ t : ℝ) (u : Angle) :
    phaseTest k θ t (((π/k:ℝ):Angle)+u) = exp (-(t*cos (k*arg u+θ))) := by
  let v := arg (((π/k:ℝ):Angle)+u)
  have he : (v : Angle) = ((π/k + arg u : ℝ) : Angle) := by
    rw [AddCircle.coe_add,arg_coe,arg_coe]
  have trig : cos (k*v+θ) = cos (k*(π/k+arg u)+θ) := by
    obtain ⟨hs,hc⟩ := trig_eq he
    rcases hk with rfl|rfl <;> simp only [one_mul,cos_add,cos_two_mul,sin_two_mul,hs,hc]
  have h0 : k ≠ 0 := by rcases hk with rfl|rfl <;> norm_num
  change exp (t*cos (k*v+θ)) = _
  rw [trig,mul_add,mul_div_cancel₀ _ h0,add_assoc,add_comm π,cos_add_pi,mul_neg]

lemma phase_mgf (hk : k = 1 ∨ k = 2) (θ t : ℝ) :
    (∫ u, phaseTest k θ t u ∂(AddCircle.haarAddCircle : Measure Angle)) ≤ exp (t^2/2) := by
  let μ : Measure Angle := AddCircle.haarAddCircle
  let s : Angle := ((π/k:ℝ) : Angle)
  let f := phaseTest k θ t
  have hf : Integrable f μ := phaseTest_int k θ t
  have hg : Integrable (fun u => f (s+u)) μ :=
    by
      have he (u : Angle) : f (s+u) = phaseTest k θ (-t) u := by
        rw [show f (s+u) = _ from phaseTest_shift hk θ t u,phaseTest,neg_mul]
      simp_rw [he]
      exact phaseTest_int _ _ _
  have h : (∫ u, f u + f (s+u) ∂μ) ≤ ∫ _ : Angle, 2 * exp (t^2/2) ∂μ := by
    refine integral_mono (hf.add hg) (integrable_const _) (fun u => ?_)
    let z := t * cos (k*arg u+θ)
    have hsq : z^2 ≤ t^2 := by
      unfold z
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by
        nlinarith [cos_sq_add_sin_sq (k*arg u+θ),sq_nonneg (sin (k*arg u+θ))])
    have hcos := cosh_bound (abs_nonneg z)
    rw [cosh_abs,sq_abs,cosh_eq] at hcos
    change phaseTest k θ t u + phaseTest k θ t (s+u) ≤ _
    rw [phaseTest_shift hk]
    change exp z + exp (-z) ≤ _
    linarith [exp_le_exp.mpr (show z^2/2 ≤ t^2/2 by linarith)]
  rw [integral_add hf hg,integral_add_left_eq_self f s,integral_const,
    probReal_univ,one_smul] at h
  change (∫ u, f u ∂μ) ≤ _
  linarith

def projection (k θ : ℝ) (x : Positions n) := mode (lift x) k θ

lemma projection_meas (k θ : ℝ) : Measurable (projection (n := n) k θ) := by
  have hc : Continuous (fun x : Vec n => mode x k θ) := by unfold mode; fun_prop
  exact hc.measurable.comp lift_meas

lemma projection_int (n : ℕ) (k θ t : ℝ) :
    Integrable (fun x => exp (t * n * projection k θ x)) (uniform n) := by
  have hm : Measurable (fun x : Positions n => exp (t * n * projection k θ x)) :=
    (measurable_const.mul (projection_meas (n := n) k θ)).exp
  haveI : IsProbabilityMeasure (uniform n) := inferInstance
  by_cases hn : n = 0
  · subst n; simp
  haveI : NeZero n := ⟨hn⟩
  refine (integrable_const (exp |t * (n:ℝ)|)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  refine exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (mean_bound fun i => abs_cos_le_one _)

lemma projection_mgf (hk : k = 1 ∨ k = 2) (n : ℕ) [NeZero n] (θ t : ℝ) :
    (∫ x, exp (t * n * projection k θ x) ∂uniform n) ≤ exp (n * (t^2/2)) := by
  have he (x : Positions n) : exp (t * n * projection k θ x) = ∏ i, phaseTest k θ t (x i) := by
    rw [projection,mode,← mul_assoc,mul_assoc t (n:ℝ),
      mul_inv_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast NeZero.ne n),mul_one,
      Finset.mul_sum,Real.exp_sum]
    rfl
  simp_rw [he]
  rw [uniform,integral_fintype_prod_eq_pow,Fintype.card_fin,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (integral_nonneg (fun _ => (exp_pos _).le)) (phase_mgf hk θ t) _

lemma projection_tail (hk : k = 1 ∨ k = 2) (n : ℕ) [NeZero n] (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    uniform n {x | t ≤ projection k θ x} ≤ ENNReal.ofReal (exp (-(n:ℝ)*t^2/2)) := by
  let S := {x : Positions n | t ≤ projection k θ x}
  have hm : MeasurableSet S := measurableSet_le measurable_const (projection_meas _ _)
  have hc := exp_pos (t * n * t)
  have hi := projection_int n k θ t
  have h : (uniform n).real S * exp (t * n * t) ≤ exp (n * (t^2/2)) := by
    rw [← smul_eq_mul,← setIntegral_const]
    refine le_trans (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hi.integrableOn
      hm (fun x hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (by positivity)))) ?_
    exact (setIntegral_le_integral hi (Eventually.of_forall fun _ => (exp_pos _).le)).trans
      (projection_mgf hk n θ t)
  have e := (le_div_iff₀ hc).mpr h
  rw [← exp_sub,show (n:ℝ)*(t^2/2)-t*n*t = -(n:ℝ)*t^2/2 by ring] at e
  exact (ENNReal.ofReal_toReal (measure_ne_top (uniform n) S)).symm.trans_le
    (ENNReal.ofReal_le_ofReal e)

end Gases.RingGas.Concentration
