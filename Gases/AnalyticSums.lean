module

public import Gases.AnalyticLattice

@[expose] public section
/-! Locally analytic lattice sums. The proof uses the bounded sequence algebra
and continuous linear summation, without complexifying either coordinate. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface BoundedContinuousFunction
set_option maxHeartbeats 600000
variable {s : Set Index} {a e : ℝ} {p : Point}

lemma w_le (u : Seq s) (j : s) :
    ‖1 / scale j ^ 4 * u j‖ ≤ (1 / scale j ^ 4) * ‖u‖ := by
  have hp := scale_pos j
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm j) (by positivity)

lemma w_sum (u : Seq s) : Summable (fun j : s => 1 / scale j ^ 4 * u j) :=
  Summable.of_norm_bounded ((weight_sum.subtype (fun i => i ∈ s)).mul_right ‖u‖) (w_le u)

def weighted (s : Set Index) : Seq s →L[ℝ] ℝ := by
  let L : Seq s →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∑' j : s, 1 / scale j ^ 4 * u j
      map_add' := by
        intro u v
        rw [← (w_sum u).tsum_add (w_sum v)]
        apply tsum_congr; intro j; rw [add_apply,mul_add]
      map_smul' := by
        intro c u
        simp only [smul_apply,smul_eq_mul,RingHom.id_apply,← tsum_mul_left]
        apply tsum_congr; intro j; ring }
  refine L.mkContinuous (∑' j : s, 1 / scale j ^ 4) ?_
  intro u
  change ‖∑' j : s, 1 / scale j ^ 4 * u j‖ ≤ _
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (w_sum u).norm).trans
    ((w_sum u).norm.tsum_le_tsum (w_le u) ((weight_sum.subtype (fun i => i ∈ s)).mul_right ‖u‖))

def loc (e : ℝ) (j : Index) (p : Point) :=
  exp (2*offset e + 4*size e / (r j p + size e))

def localSeq (s : Set Index) (e : ℝ) (p : Point) : Seq s :=
  NormedSpace.exp ((2*offset e) • (1 : Seq s) +
    (4*size e) • (wt s * Ring.inverse (poly s (-size e) p)))

lemma exp_eval (u : Seq s) (j : s) : NormedSpace.exp u j = exp (u j) := by
  let f : Seq s →+* ℝ :=
    { toFun := fun v => v j
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp f (evalCLM ℝ j).continuous u

lemma neg_unit (s : Set Index) (ha : 0 < size e) (p : Point) : IsUnit (poly s (-size e) p) :=
  poly_unit fun j _ => (neg_lt_zero.mpr ha).trans_le (r_nn j p) |>.ne'

lemma localSeq_at (ha : 0 < size e) (p : Point) (j : s) : localSeq s e p j = loc e j p := by
  rw [localSeq,exp_eval,add_apply,smul_apply,smul_apply,mul_apply,inv_at (neg_unit s ha p)]
  change exp ((2*offset e)*1 + 4*size e * (1/scale j * (scale j/(r j p - -size e)))) = _
  unfold loc
  have hp := scale_pos j
  have hr := r_nn j p
  rw [sub_neg_eq_add]
  congr 1
  field_simp

lemma localSeq_analytic (s : Set Index) (ha : 0 < size e) (p : Point) :
    AnalyticAt ℝ (localSeq s e) p := by
  have h : AnalyticAt ℝ (fun z => (2*offset e) • (1 : Seq s) +
      (4*size e) • (wt s * Ring.inverse (poly s (-size e) z))) p :=
    analyticAt_const.add ((analyticAt_const (v := 4*size e)).smul ((analyticAt_const (v := wt s)).mul
      (inverse_analytic (neg_unit s ha p))))
  exact (NormedSpace.exp_analytic _).comp h

def raw (a : ℝ) (p : Point) (j : Index) := 1 / (r j p - a)^4
def sum (s : Set Index) (a : ℝ) (p : Point) := ∑' j : s, raw a p j
def capSum (s : Set Index) (e : ℝ) (p : Point) := ∑' j : s, raw (size e) p j * loc e j p

lemma raw_eq (hu : IsUnit (poly s a p)) (j : s) :
    raw a p j = 1 / scale j ^ 4 * (Ring.inverse (poly s a p)^4) j := by
  rw [raw,pow_apply,inv_at hu,div_pow,← mul_div_assoc,one_div (scale j^4),
    inv_mul_cancel₀ (pow_ne_zero 4 (scale_pos j).ne')]

lemma raw_summable (h : ∀ j ∈ s, r j p ≠ a) : Summable (fun j : s => raw a p j) :=
  (w_sum (Ring.inverse (poly s a p) ^ 4)).congr (fun j => (raw_eq (poly_unit h) j).symm)

lemma cap_summable (ha : 0 < size e) (h : ∀ j ∈ s, r j p ≠ size e) :
    Summable (fun j : s => raw (size e) p j * loc e j p) := by
  apply (w_sum (Ring.inverse (poly s (size e) p)^4 * localSeq s e p)).congr
  intro j
  rw [raw_eq (poly_unit h),mul_apply,localSeq_at ha,mul_assoc]

lemma sum_analytic (h : ∀ j ∈ s, r j p ≠ a) : AnalyticAt ℝ (sum s a) p := by
  have hu := poly_unit h
  have hh : AnalyticAt ℝ (fun z => weighted s (Ring.inverse (poly s a z)^4)) p :=
    ((weighted s).analyticAt _).comp ((inverse_analytic hu).pow 4)
  refine hh.congr ?_
  filter_upwards [(poly_analytic s a p).continuousAt.eventually (Units.isOpen.mem_nhds hu)]
    with z hz
  exact tsum_congr (fun j => (raw_eq hz j).symm)

lemma capSum_analytic (ha : 0 < size e) (h : ∀ j ∈ s, r j p ≠ size e) :
    AnalyticAt ℝ (capSum s e) p := by
  have hu := poly_unit h
  have hh : AnalyticAt ℝ
      (fun z => weighted s (Ring.inverse (poly s (size e) z)^4 * localSeq s e z)) p :=
    ((weighted s).analyticAt _).comp (((inverse_analytic hu).pow 4).mul (localSeq_analytic s ha p))
  refine hh.congr ?_
  filter_upwards [(poly_analytic s (size e) p).continuousAt.eventually (Units.isOpen.mem_nhds hu)]
    with z hz
  change IsUnit (poly s (size e) z) at hz
  change (∑' j : s, 1 / scale j ^ 4 *
    (Ring.inverse (poly s (size e) z)^4 * localSeq s e z) j) = _
  unfold capSum
  apply tsum_congr; intro j
  rw [raw_eq hz,mul_apply,localSeq_at ha,mul_assoc]

end Gases.Approx.Grid

