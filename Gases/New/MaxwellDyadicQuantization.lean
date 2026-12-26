module

public import Gases.New.MaxwellDyadicFull

@[expose] public section
/-! The finite number of atoms imposes a second lower bound,
independent of the motion. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology


variable {n : ℕ} {r : ℝ}

def rectangle (x : Particle) (r : ℝ) :=
  arc (arg x.1) r ×ˢ ball x.2 r

lemma rectangle_meas (x : Particle) (r : ℝ) : MeasurableSet (rectangle x r) :=
  (arc_open _ _).measurableSet.prod isOpen_ball.measurableSet

lemma inside (x y : Particle) (h : cost x y < r) : y ∈ rectangle x r := by
  obtain ⟨d,hd,he⟩ := optimal_difference y.1 x.1
  unfold cost at h
  refine ⟨⟨arg x.1+d,?_,?_⟩,?_⟩
  · rw [mem_ball,Real.dist_eq,add_sub_cancel_left,he,dist_comm]
    linarith [dist_nonneg (x:=x.2) (y:=y.2)]
  · change ((arg x.1+d:ℝ):Angle) = y.1
    rw [AddCircle.coe_add,arg_coe,hd,add_sub_cancel]
  rw [mem_ball,dist_comm]
  linarith [dist_nonneg (x:=x.1) (y:=y.1)]

lemma normal_ball (v : ℝ) :
    normal (ball v r) ≤ ENNReal.ofReal r := by
  rw [normal,gaussianReal_apply _ one_ne_zero]
  have hb (x : ℝ) : gaussianPDF 0 1 x ≤ ENNReal.ofReal (1/2) := by
    rw [gaussianPDF,←gauss_eq,gauss]
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_of_le_one_right pref_pos.le
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]) : bell x ≤ 1)).trans
    rw [pref,←one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three]))
  apply le_trans (lintegral_mono hb) _
  rw [setLIntegral_const,Real.volume_ball,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma rectangle_mass (x : Particle) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    equilibrium (rectangle x r) ≤ ENNReal.ofReal (r^2/3) := by
  rw [equilibrium,rectangle,Measure.prod_prod,angular,arc_measure _ hr']
  apply (mul_le_mul_of_nonneg_left (normal_ball _) (zero_le)).trans
  rw [←ENNReal.ofReal_mul (by positivity),div_mul_eq_mul_div,←sq]
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) Real.pi_gt_three.le)

variable [NeZero n]

lemma row_cost (P : Transport n equilibrium) (i : Fin n) (x : Particle) :
    2/(3*√(n:ℝ)) ≤ ∫ y, cost x y ∂P.row i := by
  let r := 1/√(n:ℝ)
  let S := rectangle x r
  have hn := size_pos n
  have hr : 0 < r := by unfold r;positivity
  have hr' : r ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos n)) (Real.sqrt_nonneg _)
  have hm : MeasurableSet S := rectangle_meas _ _
  have he : P.row i S ≤ (n:ℝ≥0∞)*equilibrium S := by
    change P.row i S ≤ ((n:ℝ≥0∞) • equilibrium) S
    rw [← P.total,Measure.finsetSum_apply]
    exact Finset.single_le_sum (f:=fun i => P.row i S) (fun _ _ => zero_le) (Finset.mem_univ _)
  have hh : P.row i S ≤ ENNReal.ofReal (1/3) := by
    apply (he.trans (mul_le_mul_of_nonneg_left (rectangle_mass x hr.le hr') (zero_le))).trans
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hn.le]
    apply ENNReal.ofReal_le_ofReal
    rw [show r^2 = 1/n by unfold r; rw [div_pow,one_pow,sq_sqrt hn.le]]
    field_simp
    exact le_rfl
  have h₀ : (P.row i).real S ≤ 1/3 := by
    have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rwa [ENNReal.toReal_ofReal (by norm_num)] at hu
  have hb : ∫ y, Sᶜ.indicator (fun _ => r) y ∂P.row i ≤ ∫ y, cost x y ∂P.row i := by
    apply integral_mono ((integrable_const r).indicator hm.compl)
      (P.integrable (cost_integrable equilibrium_moment x) i)
    intro y
    by_cases h : y ∈ Sᶜ
    · rw [indicator_of_mem h]
      exact le_of_not_gt (fun hl => h (inside _ _ hl))
    rw [indicator_of_notMem h]
    exact cost_nonneg _ _
  rw [integral_indicator_const _ hm.compl,smul_eq_mul,measureReal_compl hm,probReal_univ] at hb
  apply le_trans _ hb
  rw [show 2/(3*√(n:ℝ)) = 2/3*r by unfold r;field_simp]
  exact mul_le_mul_of_nonneg_right (by linarith) hr.le

theorem quantization (p : Gas n) :
    2/(3*√(n:ℝ)) ≤ wasserstein equilibrium p := by
  apply le_ciInf
  intro P
  rw [Transport.price,avg,le_div_iff₀ (size_pos n),mul_comm]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using!
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row_cost P i (label p i))

end Gases.RingGas.Maxwell.Dyadic
