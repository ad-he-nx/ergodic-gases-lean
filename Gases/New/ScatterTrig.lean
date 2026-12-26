module

public import Gases.New.ScatterLine

@[expose] public section
/-! Fréchet smoothness of a damped plane wave on the space of bounded
continuous functions. The differential shifts the phase by π/2 and
raises the polynomial weight by one. -/
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff

namespace WeightedPhase

abbrev Args := (ℝ × ℝ) × Line
abbrev Time := ℝ × Unit

def axis (k : ℝ) (p : Args) (z : Time) :=
  k * (p.1.1 + 2 * τ z * p.1.2 + exp (-τ z) * p.2 z)

lemma axis_bound (k : ℝ) (p : Args) (z : Time) :
    |axis k p z| ≤ (2*|k|)*‖p‖ * (1 + τ z) := by
  have ht := τ_nonneg z
  have h₁ : |p.1.1| ≤ ‖p‖ := by
    rw [← norm_eq_abs]
    exact (norm_fst_le p.1).trans (norm_fst_le p)
  have h₂ : |p.1.2| ≤ ‖p‖ := by
    rw [← norm_eq_abs]
    exact (norm_snd_le p.1).trans (norm_fst_le p)
  have h₃ : |p.2 z| ≤ ‖p‖ := by
    rw [← norm_eq_abs]
    exact (p.2.norm_coe_le_norm _).trans (norm_snd_le p)
  have hx : |exp (-τ z)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff];linarith
  rw [axis,abs_mul,show 2*|k| *‖p‖*(1+τ z)=|k| *(‖p‖+2*τ z*‖p‖+1*‖p‖) by ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add h₁ ?_)) ?_
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*τ z)]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  rw [abs_mul]
  exact mul_le_mul hx h₃ (abs_nonneg _) zero_le_one

lemma bounded_axis (k : ℝ) (p : Args) (z : Time) :
    ‖axis k p z / (1 + τ z)‖ ≤ (2*|k|)*‖p‖ := by
  have hp : 0 < 1+τ z := by linarith [τ_nonneg z]
  rw [norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact axis_bound k p z

def phaseMap (k : ℝ) : Args →ₗ[ℝ] Line where
  toFun p := .ofNormedAddCommGroup _ (by
    unfold axis
    exact Continuous.div (by fun_prop) (by fun_prop) (fun z => by linarith [τ_nonneg z]))
    _ (bounded_axis k p)
  map_add' p q := by
    ext z
    change axis k (p+q) z / (1+τ z) = axis k p z / (1+τ z) + axis k q z / (1+τ z)
    simp only [axis,Prod.fst_add,Prod.snd_add,BoundedContinuousFunction.add_apply]
    ring
  map_smul' c p := by
    ext z
    change axis k (c • p) z / (1+τ z) = c * (axis k p z / (1+τ z))
    simp only [axis,Prod.smul_fst,Prod.smul_snd,BoundedContinuousFunction.smul_apply,smul_eq_mul]
    ring

def phase (k : ℝ) : Args →L[ℝ] Line :=
  (phaseMap k).mkContinuous (2*|k|) fun p =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (bounded_axis k p)

lemma phase_apply (k : ℝ) (p : Args) (z : Time) :
    phase k p z = axis k p z / (1+τ z) := rfl


lemma cos_taylor (x y : ℝ) :
    |cos (x + y) - cos x - cos (x + π/2) * y| ≤ y^2 := by
  let f (t : ℝ) := cos (x + t * y)
  let d (t : ℝ) := -sin (x + t * y) * y
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    simpa [f,d] using! (((hasDerivAt_id' t).mul_const y).const_add x).cos
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => hd t)
  simp only [f,d,zero_mul,one_mul,add_zero,sub_zero,div_one] at he
  rw [← he,cos_add_pi_div_two,←sub_mul,abs_mul,neg_sub_neg]
  have h := abs_sin_sub_sin_le x (x+t*y)
  rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos ht.1] at h
  apply (mul_le_mul_of_nonneg_right (h.trans
    (mul_le_of_le_one_left (abs_nonneg _) ht.2.le)) (abs_nonneg _)).trans_eq
  rw [←sq,sq_abs]

variable {a : Line} {C : ℝ} (h : ∀ z, |a z| ≤ C * exp (-τ z))
include h

lemma amplitude (m : ℕ) (z : Time) :
    |a z| * (1+τ z)^m ≤ |C| * exp 1 * m.factorial := by
  have ht := τ_nonneg z
  have hp := Real.pow_div_factorial_le_exp (1+τ z) (by linarith) m
  rw [div_le_iff₀ (by positivity)] at hp
  have hu := (h z).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le)
  apply (mul_le_mul hu hp (by positivity) (by positivity)).trans_eq
  rw [←mul_assoc, mul_assoc |C|,←exp_add,show -τ z + (1+τ z)=1 by ring]

def carrier (m : ℕ) (k θ : ℝ) (p : Args) : Line :=
  .ofNormedAddCommGroup (fun z => a z * (1+τ z)^m * cos (axis k p z + θ))
    (by unfold axis; fun_prop) (|C| * exp 1 * m.factorial) fun z => by
      rw [norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by have := τ_nonneg z;positivity :
        0 ≤ (1+τ z)^m)]
      exact (mul_le_of_le_one_right (by have := τ_nonneg z; positivity)
        (abs_cos_le_one _)).trans (amplitude h m z)


lemma carrier_eval (m : ℕ) (k θ : ℝ) (p : Args) (z : Time) :
    carrier h m k θ p z = a z * (1+τ z)^m * cos (axis k p z + θ) := rfl

def slope (m : ℕ) (k θ : ℝ) (p : Args) : Args →L[ℝ] Line :=
  ((ContinuousLinearMap.mul ℝ Line) (carrier h (m+1) k (θ+π/2) p)).comp (phase k)

lemma slope_apply (m : ℕ) (k θ : ℝ) (p q : Args) (z : Time) :
    slope h m k θ p q z =
      a z * (1+τ z)^m * (cos ((axis k p z + θ) + π/2) * axis k q z) := by
  have hp : 0 < 1+τ z := by linarith [τ_nonneg z]
  change carrier h (m+1) k (θ+π/2) p z * phase k q z = _
  rw [carrier_eval,phase_apply,← add_assoc (axis k p z),pow_succ]
  field_simp

lemma taylor (m : ℕ) (k θ : ℝ) (p q : Args) :
    ‖carrier h m k θ (p+q) - carrier h m k θ p - slope h m k θ p q‖ ≤
      |C| * exp 1 * (m+2).factorial * (2*|k|)^2 * ‖q‖^2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro z
  have ht := τ_nonneg z
  have hu : axis k (p+q) z + θ = axis k p z + θ + axis k q z := by
    simp only [axis,Prod.fst_add,Prod.snd_add,BoundedContinuousFunction.add_apply]
    ring
  rw [BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.sub_apply,
    slope_apply, carrier_eval,carrier_eval,hu,←mul_sub,←mul_sub,
    norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+τ z)^m)]
  have hs : axis k q z ^ 2 ≤ ((2*|k|)*‖q‖ * (1+τ z))^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (axis_bound _ _ _) _
  apply (mul_le_mul_of_nonneg_left ((cos_taylor _ _).trans hs) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (amplitude h (m+2) z) (sq_nonneg _)) (sq_nonneg _))
  rw [pow_add]
  exact le_of_eq (by ring)


lemma approx (m : ℕ) (k θ : ℝ) (p : Args) :
    HasFDerivAt (carrier h m k θ) (slope h m k θ p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let D := |C| * exp 1 * (m+2).factorial * (2*|k|)^2
  have ht : Tendsto (fun q : Args => D * ‖q‖) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_const.mul continuous_norm :
      Continuous (fun q : Args => D * ‖q‖)).tendsto 0
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with q hq
  apply (taylor h m k θ p q).trans
  rw [sq ‖q‖,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hq.le (norm_nonneg q)

lemma smooth (n m : ℕ) (k θ : ℝ) : ContDiff ℝ n (carrier h m k θ) := by
  induction n generalizing m θ with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero,continuous_iff_continuousAt]
    exact fun p => (approx h _ _ _ p).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    refine ⟨slope h m k θ,?_,approx h _ _ _⟩
    exact ((ContinuousLinearMap.mul ℝ Line).contDiff.comp
      (ih (m+1) (θ+π/2))).clm_comp (f := fun _ : Args => phase k) contDiff_const

end WeightedPhase

theorem smooth_trig (a : Line) (k θ : ℝ) (C : ℝ)
    (h : ∀ z, |a z| ≤ C * exp (-τ z)) :
    ∃ f : (ℝ × ℝ) × Line → Line, ContDiff ℝ ∞ f ∧
      ∀ p z, f p z = a z * cos (k * (p.1.1 + 2*τ z*p.1.2 + exp (-τ z)*p.2 z) + θ) := by
  refine ⟨WeightedPhase.carrier h 0 k θ,contDiff_infty.mpr (fun n =>
    WeightedPhase.smooth h n 0 k θ),?_⟩
  intro p z
  rw [WeightedPhase.carrier_eval,pow_zero,mul_one]
  rfl

end Gases.RingGas.Scattering
