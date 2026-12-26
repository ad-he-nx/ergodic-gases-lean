module

public import Gases.New.MaxwellDuo

@[expose] public section
/-! Control of the discretized detector against the entire class of
dual tests. The cancellation in the first harmonic uses half-period
translation of velocities under a normal distribution. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (F : Probe) (t v : ℝ)
def base (F : Probe) (v : ℝ) := ∫ x, F.eval (x,v) ∂angular
def ripple (F : Probe) (t v : ℝ) := ∫ x, cosine x * duo F t v x ∂angular
def response (F : Probe) (a t v : ℝ) := ∫ x, (1+a*cosine x) * duo F t v x ∂angular
def target (F : Probe) := ∫ p, F.eval p ∂equilibrium

lemma eval_i : Integrable F.eval equilibrium := by
  refine ((integrable_const 4).add equilibrium_moment).mono' F.cont.aestronglyMeasurable ?_
  exact ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact F.bound p.1 p.2

lemma response_eq (a : ℝ) :
    response F a t v = (base F v + base F (-v))/2 + a*ripple F t v := by
  have he (u : ℝ) : ∫ x, rack (stream F t u) x ∂angular = base F u := by
    rw [rack_average (stream_cont F t u)]
    exact integral_add_right_eq_self (fun x => F.eval (x,u)) _
  unfold response
  simp_rw [add_mul,one_mul,mul_assoc a]
  erw [integral_add (ang_i (duo_cont F t v)) (ang_i
      ((continuous_const (y := a)).mul (cosine_cont.mul (duo_cont F t v)))),integral_const_mul]
  unfold ripple duo
  rw [integral_div,integral_add (ang_i (rack_cont (stream_cont F t v)))
    (ang_i (rack_cont (stream_cont F t (-v)))),he,he]
  rfl

lemma ripple_bound : |ripple F t v| ≤ 4 := by
  have h : ripple F t v = ∫ x, cosine x * (duo F t v x - duo F t v 0) ∂angular := by
    unfold ripple
    simp_rw [mul_sub]
    erw [integral_sub (ang_i (cosine_cont.mul (duo_cont F t v)))
      (ang_i (cosine_cont.mul (continuous_const (y := duo F t v 0)))),integral_mul_const,cosine_zero,zero_mul,sub_zero]
    rfl
  rw [h]
  apply ang_mean
  intro x
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cosine_le x)).trans
    ((duo_x F t v _ _).trans ((angle_bound _ _).trans Real.pi_lt_four.le))

lemma ripple_lip (w : ℝ) :
    |ripple F t v - ripple F t w| ≤ (1+|t|)*|v-w| := by
  unfold ripple
  erw [← integral_sub (ang_i (cosine_cont.mul (duo_cont F t v)))
    (ang_i (cosine_cont.mul (duo_cont F t w)))]
  apply ang_mean
  intro x
  simp only [Pi.mul_apply]
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cosine_le _)).trans (duo_v F t v w _)

lemma ripple_cont : Continuous (ripple F t) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨1+|t|,by positivity⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  exact ripple_lip F t x y

lemma ripple_flip {a : ℝ} (ha : t*a = π) :
    |ripple F t v + ripple F t (v+a)| ≤ |a| := by
  unfold ripple
  rw [← integral_add_right_eq_self (μ := angular) (fun x => cosine x * duo F t (v+a) x) (π:Angle)]
  have he : Continuous (fun x => cosine (x+(π:Angle)) * duo F t (v+a) (x+(π:Angle))) :=
    (cosine_cont.mul (duo_cont F t (v+a))).comp (continuous_id.add continuous_const)
  erw [← integral_add (ang_i (cosine_cont.mul (duo_cont F t v))) (ang_i he)]
  apply ang_mean
  intro x
  simp only [Pi.mul_apply]
  rw [cosine_flip,neg_mul,← sub_eq_add_neg,← mul_sub,abs_mul,abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cosine_le _)).trans (duo_half F t v ha _)

lemma ripple_mix (ht : 0 ≤ t) :
    |∫ v, ripple F t v ∂normal| ≤ 136/(1+t) := by
  by_cases h : 1 ≤ t
  · have ht' : 0 < t := by linarith
    have ha : 0 < π/t := by positivity
    have ha' : π/t ≤ 4 := (div_le_iff₀ ht').mpr (by linarith [Real.pi_lt_four])
    apply (shift_cancel (ripple_cont F t) (ripple_bound F t) ha.le ha'
      (fun x => by simpa only [abs_of_pos ha] using! ripple_flip F t x (mul_div_cancel₀ π ht'.ne'))).trans
    field_simp
    nlinarith [Real.pi_lt_four]
  have H := norm_integral_le_of_norm_le_const (μ := normal) (f := ripple F t) (C := 4)
    (ae_of_all _ (by simpa using! ripple_bound F t))
  simp only [Real.norm_eq_abs,probReal_univ,mul_one] at H
  exact H.trans ((le_div_iff₀ (by positivity)).mpr (by linarith))


lemma base_i : Integrable (base F) normal := (eval_i F).integral_prod_right
lemma base_neg_i : Integrable (fun v => base F (-v)) normal := by
  have H := base_i F
  have hm : normal.map (fun x => -x) = normal := by rw [normal,gaussianReal_map_neg,neg_zero]
  exact ((show Integrable (base F) (normal.map (fun x => -x)) by rwa [hm]).comp_measurable
    (by fun_prop))

lemma response_i (a : ℝ) : Integrable (response F a t) normal := by
  simp_rw [show response F a t = fun x => (base F x+base F (-x))/2+a*ripple F t x from
    funext fun _ => response_eq _ _ _ _]
  exact (((base_i F).add (base_neg_i F)).div_const _).add
    ((i_bdd (ripple_cont F t) (ripple_bound F t)).const_mul a)

lemma response_mix (ht : 0 ≤ t) {a : ℝ} (ha : |a| ≤ 1) :
    |(∫ v, response F a t v ∂normal) - target F| ≤ 136/(1+t) := by
  have hu : ∫ x, base F x ∂normal = target F := (integral_prod_symm _ (eval_i F)).symm
  have hn : ∫ x, base F (-x) ∂normal = target F := by
    have hm : normal.map (fun x => -x) = normal := by rw [normal,gaussianReal_map_neg,neg_zero]
    rw [← integral_map (show AEMeasurable (fun x : ℝ => -x) normal from
      (measurable_neg).aemeasurable) (by rw [hm]; exact (base_i F).aestronglyMeasurable),hm,hu]
  simp_rw [response_eq]
  have hi : Integrable (fun x => (base F x+base F (-x))/2) normal :=
    ((base_i F).add (base_neg_i F)).div_const _
  rw [integral_add hi ((i_bdd (ripple_cont F t) (ripple_bound F t)).const_mul a),
    integral_div,integral_add (base_i F) (base_neg_i F),hu,hn,integral_const_mul,
    show (target F+target F)/2=target F by ring,add_sub_cancel_left,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (ripple_mix F t ht)

lemma response_bdd {a : ℝ} (ha : |a| ≤ 1) : |response F a t v| ≤ 10 + 2*|v| := by
  apply ang_mean
  intro x
  rw [abs_mul]
  have hu : |1+a*cosine x| ≤ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_one,abs_mul]; linarith [mul_le_of_le_one_left (abs_nonneg (cosine x)) ha,cosine_le x]
  exact (mul_le_mul hu (duo_bdd _ _ _ _) (abs_nonneg _) (by norm_num)).trans (by linarith)

lemma response_lip {a : ℝ} (ha : |a| ≤ 1) (w : ℝ) :
    |response F a t v - response F a t w| ≤ 2*((1+|t|)*|v-w|) := by
  have hi (u : ℝ) : Integrable (fun x => (1+a*cosine x)*duo F t u x) angular :=
    ang_i ((continuous_const.add (continuous_const.mul cosine_cont)).mul (duo_cont F t u))
  unfold response
  rw [← integral_sub (hi v) (hi w)]
  apply ang_mean
  intro x
  rw [← mul_sub,abs_mul]
  have hu : |1+a*cosine x| ≤ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_one,abs_mul]; linarith [mul_le_of_le_one_left (abs_nonneg (cosine x)) ha,cosine_le x]
  exact mul_le_mul hu (duo_v F t v w x) (abs_nonneg _) (by norm_num)

lemma response_lattice {r a : ℝ} (hr : 10 ≤ r) (ht : t ∈ Icc 0 (horizon r)) (ha : |a| ≤ 1) :
    |(∑ j ∈ cells r, wt r j * response F a t (vel r j)) - target F| ≤
      100/r + 136/(1+t) := by
  have hh : 0 < r := by linarith
  apply (abs_sub_le _ (∫ v, response F a t v ∂normal) _).trans
  refine add_le_add (quad_abs hr (response_i F t a) (fun x => response_bdd F t x ha) ?_)
    (response_mix F t ht.1 ha)
  intro j hj x hx
  apply (response_lip F t (vel r j) ha x).trans
  rw [abs_of_nonneg ht.1]
  apply le_trans (b := 2*((1+horizon r)*mesh r))
  · have := ht.1; have := large hr; gcongr; exact ht.2; exact bin_err hr hx
  unfold horizon mesh
  field_simp
  linarith [pow_le_pow_left₀ (by norm_num) hr 4]

end Gases.RingGas.Maxwell
