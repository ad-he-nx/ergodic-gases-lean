module

public import Gases.AnalyticConvergence

@[expose] public section
/-! The kernel commutes with every fixed directional derivative. Therefore
a single sequence of analytic functions approximates the whole smooth jet,
with uniform estimates in every prescribed finite collection of directions. -/
noncomputable section
namespace Gases.Approx.Trig
open Real Set Filter Topology Pole Surface MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 600000
variable {F G : Point → ℝ} {E : Scalar}

lemma dir_average (hf : Reg F) (h : torus F) (n : ℕ) (v : Point) :
    dir v (average F n) = average (dir v F) n := by
  let μ : Measure Point := volume.restrict box
  haveI : IsFiniteMeasure μ := ⟨by
    unfold μ; rw [Measure.restrict_apply_univ]; exact compact.measure_lt_top⟩
  have hd := dir_reg hf v
  obtain ⟨C,hC,hb⟩ := (h.dir_inv v).bound hd.continuous
  funext p
  let A (t : ℝ) (q : Point) := K q^n * F (p+t • v+q)
  let B (t : ℝ) (q : Point) := K q^n * dir v F (p+t • v+q)
  have ci (t : ℝ) : Continuous (A t) := by
    have := hf.continuous
    unfold A K; fun_prop
  have cj (t : ℝ) : Continuous (B t) :=
    (K_cont.pow n).mul (hd.continuous.comp (continuous_const.add continuous_id))
  have bi (t : ℝ) (q : Point) : ‖B t q‖ ≤ 4^n*C := by
    unfold B
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (K_nn q) _)]
    exact mul_le_mul (pow_le_pow_left₀ (K_nn q) (K_le q) n) (hb _) (abs_nonneg _) (by positivity)
  have hi (q : Point) (t : ℝ) : HasDerivAt (fun z => A z q) (B t q) t := by
    have H := (has_dir hf v (p+q) t).const_mul (K q^n)
    unfold A B
    simp_rw [add_right_comm p _ q,dir_eq hf]
    exact H
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := A) (F' := B)
    (bound := fun _ => 4^n*C) (x₀ := (0:ℝ)) univ_mem
    (Eventually.of_forall (fun t => (ci t).aestronglyMeasurable)) (int (ci _))
    (cj _).aestronglyMeasurable (Eventually.of_forall (fun q t _ => bi t q))
    (integrable_const _) (Eventually.of_forall (fun q t _ => hi q t))).2
  have hl := (H.div_const (mass n)).deriv
  simp only [A,B,zero_smul,add_zero] at hl
  exact hl

lemma jet_average (hf : Reg F) (h : torus F) (n : ℕ) (l : List Point) :
    jet l (average F n) = average (jet l F) n := by
  induction l generalizing F with
  | nil => rfl
  | cons v l ih =>
    rw [jet,dir_average hf h,ih (dir_reg hf v) (h.dir_inv v),jet]

lemma jet_add (h : Reg F) (g : Reg G) (l : List Point) :
    jet l (fun p => F p + G p) = fun p => jet l F p + jet l G p := by
  induction l generalizing F G with
  | nil => rfl
  | cons v l ih => rw [jet,dir_add h g,ih (dir_reg h v) (dir_reg g v),jet,jet]

lemma jet_sub (h : Reg F) (g : Reg G) (l : List Point) :
    jet l (fun p => F p - G p) = fun p => jet l F p - jet l G p := by
  induction l generalizing F G with
  | nil => rfl
  | cons v l ih => rw [jet,dir_sub h g,ih (dir_reg h v) (dir_reg g v),jet,jet]

def Vanishes (G : ℕ → Func) :=
  ∀ (l : List Point) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ p, |jet l (G n) p| < ε

theorem vanishes_average (hf : Reg F) (h : torus F) :
    Vanishes (fun n p => average F n p - F p) := by
  intro l ε he
  filter_upwards [uniform_average (jet_reg hf l).continuous (h.jet_inv l) he] with n hn
  rw [jet_sub (average_reg hf.continuous h n) hf,jet_average hf h]
  exact hn

variable {U : ℕ → Func}

theorem Vanishes.mul (hu : Vanishes U) (hu' : ∀ n, Reg (U n)) (hf : Reg F) (h : torus F) :
    Vanishes (fun n p => F p * U n p) := by
  intro l
  induction l generalizing U F with
  | nil =>
    intro ε he
    obtain ⟨C,hc,hC⟩ := h.bound hf.continuous
    filter_upwards [hu [] (ε/C) (by positivity)] with n hn
    intro p
    have hn' : |U n p| < ε/C := hn p
    change |F p * U n p| < ε
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hC p) (abs_nonneg _))
      (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hn')
  | cons v l ih =>
    intro ε he
    have hu₂ : Vanishes (fun n => dir v (U n)) := fun l => hu (v::l)
    have h₁ := ih hu₂ (fun n => dir_reg (hu' n) v) hf h (ε/2) (by positivity)
    have h₂ := ih hu hu' (dir_reg hf v) (h.dir_inv v) (ε/2) (by positivity)
    filter_upwards [h₁,h₂] with n hn hn'
    intro p
    rw [jet,dir_mul hf (hu' n)]
    simp_rw [mul_comm (U n _) (dir v F _)]
    rw [jet_add (hf.mul (dir_reg (hu' n) v)) ((dir_reg hf v).mul (hu' n))]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [hn p,hn' p])

end Gases.Approx.Trig

