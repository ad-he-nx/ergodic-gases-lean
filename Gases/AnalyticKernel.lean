module

public import Gases.AnalyticTorus
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section
/-! A power kernel on the original period square. Translation of a periodic
integral moves the parameter into the trigonometric kernel, exhibiting the
average as an analytic function. -/
noncomputable section
namespace Gases.Approx.Trig
open Real Set Filter Topology Pole Surface MeasureTheory BoundedContinuousFunction
open scoped ContDiff
set_option maxHeartbeats 600000
variable {F : Point → ℝ} {E : Scalar}

def K (p : Point) := 2+cos p.1+cos p.2
def mass (n : ℕ) := ∫ q in box, K q^n
def average (F : Func) (n : ℕ) (p : Point) := (∫ q in box, K q^n * F (p+q))/mass n

lemma K_cont : Continuous K := by unfold K; fun_prop
lemma K_nn (p : Point) : 0 ≤ K p := by
  unfold K; linarith [neg_one_le_cos p.1,neg_one_le_cos p.2]
lemma K_le (p : Point) : K p ≤ 4 := by
  unfold K; linarith [cos_le_one p.1,cos_le_one p.2]

lemma double_integral (hf : Continuous F) :
    (∫ p in box, F p) = (∫ x in (-π)..π, ∫ y in (-π)..π, F (x,y)) := by
  have H := int hf
  unfold box at H ⊢
  rw [Measure.volume_eq_prod] at H ⊢
  rw [setIntegral_prod F H]
  simp_rw [intervalIntegral.integral_of_le (neg_le_self pi_pos.le),integral_Icc_eq_integral_Ioc]

lemma swap_integral (hf : Continuous F) :
    (∫ p in box, F p) = (∫ p in box, F (p.2,p.1)) := by
  have H := int hf
  unfold box IntegrableOn at H
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at H
  have hg : Continuous (fun p : Point => F (p.2,p.1)) := by fun_prop
  rw [double_integral hg]
  unfold box
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm F H]
  simp_rw [intervalIntegral.integral_of_le (neg_le_self pi_pos.le),integral_Icc_eq_integral_Ioc]

lemma reflect_integral (hf : Continuous F) :
    (∫ p in box, F p) = (∫ p in box, F (-p.1,p.2)) := by
  have hg : Continuous (fun p : Point => F (-p.1,p.2)) := by fun_prop
  rw [double_integral hf,double_integral hg]
  rw [intervalIntegral.integral_comp_neg (fun x => ∫ y in (-π)..π, F (x,y)),neg_neg]

private lemma shift_one {f : ℝ → ℝ} (h : Function.Periodic f (2*π)) (d : ℝ) :
    (∫ x in (-π)..π, f (d+x)) = ∫ x in (-π)..π, f x := by
  rw [intervalIntegral.integral_comp_add_left]
  convert! h.intervalIntegral_add_eq (d + -π) (-π) using 1 <;> ring_nf

lemma shift_integral (hf : Continuous F) (h : torus F) (p : Point) :
    (∫ q in box, F (p+q)) = ∫ q in box, F q := by
  have hg : Continuous (fun q => F (p+q)) := by fun_prop
  rw [double_integral hg,double_integral hf]
  have hi (x : ℝ) : (∫ y in (-π)..π, F (p+(x,y))) = ∫ y in (-π)..π, F (p.1+x,y) :=
    shift_one (f := fun z => F (p.1+x,z)) (h.2 _) p.2
  have ho : Function.Periodic (fun x => ∫ y in (-π)..π, F (x,y)) (2*π) := by
    intro x; simp_rw [h.1]
  simp_rw [hi]
  exact shift_one ho p.1

lemma shift_kernel (hf : Continuous F) (h : torus F) (n : ℕ) (p : Point) :
    average F n p = (∫ q in box, K (q-p)^n * F q)/mass n := by
  let G := fun q : Point => K (q-p)^n * F q
  have hg : Continuous G := by unfold G K; fun_prop
  have ht : torus G := by
    constructor <;> intro x y <;> simp only [G,K,Prod.fst_sub,Prod.snd_sub]
    · rw [h.1,add_sub_right_comm,cos_add_two_pi]
    rw [h.2,add_sub_right_comm,cos_add_two_pi]
  unfold average
  rw [← shift_integral hg ht p]
  simp [G]

abbrev Bounded := Point →ᵇ ℝ

def avgCLM : Bounded →L[ℝ] ℝ := by
  let L : Bounded →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ q in box, u q
      map_add' := fun u v => integral_add (int u.continuous) (int v.continuous)
      map_smul' := by
        intro c u
        simp only [smul_apply,smul_eq_mul,RingHom.id_apply,integral_const_mul] }
  refine L.mkContinuous (volume.real box) ?_
  intro u
  rw [mul_comm]
  exact norm_setIntegral_le_of_norm_le_const_ae compact.measure_lt_top
    (Eventually.of_forall (fun q => u.norm_coe_le_norm q))

def C₁ : Bounded := ofNormedAddCommGroup (fun p : Point => cos p.1) (by fun_prop)
  1 (fun p => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
def C₂ : Bounded := ofNormedAddCommGroup (fun p : Point => cos p.2) (by fun_prop)
  1 (fun p => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
def S₁ : Bounded := ofNormedAddCommGroup (fun p : Point => sin p.1) (by fun_prop)
  1 (fun p => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
def S₂ : Bounded := ofNormedAddCommGroup (fun p : Point => sin p.2) (by fun_prop)
  1 (fun p => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _)

def kernel (p : Point) : Bounded :=
  (2:ℝ) • (1 : Bounded) + (cos p.1 • C₁ + sin p.1 • S₁) + (cos p.2 • C₂ + sin p.2 • S₂)

lemma kernel_val (p q : Point) : kernel p q = K (q-p) := by
  change (2:ℝ)*1 + (cos p.1*cos q.1 + sin p.1*sin q.1) +
    (cos p.2*cos q.2 + sin p.2*sin q.2) = _
  rw [K,Prod.fst_sub,Prod.snd_sub,cos_sub,cos_sub]
  ring

attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

lemma kernel_analytic (p : Point) : AnalyticAt ℝ kernel p := by unfold kernel; fun_prop

theorem average_analytic (hf : Continuous F) (h : torus F) (n : ℕ) (p : Point) :
    AnalyticAt ℝ (average F n) p := by
  obtain ⟨C,_,hb⟩ := h.bound hf
  let A : Bounded := ofNormedAddCommGroup F hf C (fun q => by rw [Real.norm_eq_abs]; exact hb q)
  have he : average F n = fun z => avgCLM (kernel z ^ n * A) / mass n := by
    funext z
    rw [shift_kernel hf h]
    change _ = (∫ q in box, (kernel z ^ n * A) q)/mass n
    simp only [mul_apply,pow_apply,kernel_val]
    rfl
  rw [he]
  exact (((avgCLM.analyticAt _).comp
    (((kernel_analytic p).pow n).mul (analyticAt_const (v := A)))).div_const)

lemma average_reg (hf : Continuous F) (h : torus F) (n : ℕ) : Reg (average F n) :=
  contDiff_iff_contDiffAt.mpr fun p => (average_analytic hf h n p).contDiffAt

lemma average_symm (hf : Smooth₂ E) (h : Symmetric E) (n : ℕ) :
    Symmetric (fun x y => average (fun p => E p.1 p.2) n (x,y)) := by
  let F : Point → ℝ := fun p => E p.1 p.2
  have c : Continuous F := hf.continuous
  have ct (p : Point) : Continuous (fun q => K q^n * F (p+q)) := by unfold K; fun_prop
  constructor <;> intro x y <;> unfold average
  · rw [reflect_integral (ct (-x,y))]
    change (∫ p in box, K (-p.1,p.2)^n * E (-x+ -p.1) (y+p.2))/mass n = _
    simp_rw [← neg_add,h.even,K,cos_neg]
    rfl
  · rw [swap_integral (ct (x,y))]
    change (∫ p in box, K (p.2,p.1)^n * E (x+p.2) (y+p.1))/mass n = _
    simp_rw [show ∀ p : Point, K (p.2,p.1) = K p from fun p => by unfold K; dsimp; ring,
      h.swap (x+_) (y+_)]
    rfl
  change (∫ p in box, K p^n * E (x+π+p.1) (y+π+p.2))/mass n = _
  simp_rw [add_right_comm x π,add_right_comm y π,h.shift]
  rfl

end Gases.Approx.Trig

