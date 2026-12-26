module

public import Gases.New.MaxwellLattice

@[expose] public section
/-! A one-sided quadrature estimate for arbitrary nonnegative integrands. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r : ℝ} {j : ℤ}

def bin (r : ℝ) (j : ℤ) := Ico (vel r j) (vel r j + mesh r)
lemma bin_meas (r : ℝ) (j : ℤ) : MeasurableSet (bin r j) := measurableSet_Ico
lemma bin_disj (hr : 10 ≤ r) : Pairwise (fun i j => Disjoint (bin r i) (bin r j)) := by
  have hm {i j : ℤ} (h : i < j) : Disjoint (bin r i) (bin r j) := by
    have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    have he := mul_le_mul_of_nonneg_right hu (mp hr).le
    rw [add_mul,one_mul] at he
    exact disjoint_left.2 fun _ hx hy => not_lt.mpr (he.trans hy.1) hx.2
  intro i j h; exact (lt_or_gt_of_ne h).elim hm fun hh => (hm hh).symm

lemma bin_err (_hr : 10 ≤ r) {x : ℝ} (hx : x ∈ bin r j) :
    |vel r j - x| ≤ mesh r := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]

lemma bin_sq (hr : 10 ≤ r) (hj : j ∈ cells r) {x : ℝ} (hx : x ∈ bin r j) :
    |vel r j ^ 2 - x ^ 2| ≤ 3/r^3 := by
  have hh : 0 < r := by linarith
  have hj' := (cell_iff hr _).mp hj
  rw [sq_sub_sq,abs_mul,mul_comm]
  have hu : |vel r j + x| ≤ 3*r^2 := by
    rw [abs_le]
    constructor <;> nlinarith [hx.1,hx.2,(abs_le.mp hj').1,(abs_le.mp hj').2,ml hr]
  apply (mul_le_mul (bin_err hr hx) hu (abs_nonneg _) (mp hr).le).trans_eq
  unfold mesh; field_simp

lemma bin_weight (hr : 10 ≤ r) (hj : j ∈ cells r) :
    (1-2/r^3)*wt r j ≤ normal.real (bin r j) := by
  rw [Measure.real,gaussianReal_apply_eq_integral 0 (one_ne_zero),ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _)),← gauss_eq]
  have hc : ∫ _ : ℝ in bin r j, (1-2/r^3)*gauss (vel r j) = (1-2/r^3)*wt r j := by
    rw [setIntegral_const,bin,Real.volume_real_Ico,add_sub_cancel_left,
      max_eq_left (mp hr).le,smul_eq_mul,wt]
    ring
  rw [← hc]
  refine setIntegral_mono_on (integrableOn_const (by simp [bin,Real.volume_Ico]))
    (by rw [gauss_eq]; exact (integrable_gaussianPDFReal _ _).restrict)
    (bin_meas _ _) ?_
  intro x hx
  have hh : 0 < r := by linarith
  have he : 1-2/r^3 ≤ exp ((vel r j^2-x^2)/2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have h := (abs_le.mp (bin_sq hr hj hx)).1
    field_simp at h ⊢
    linarith
  apply (mul_le_mul_of_nonneg_right he (gauss_pos _).le).trans_eq
  rw [gauss,gauss,bell,bell,mul_left_comm,← exp_add]
  congr 2
  ring

lemma bin_quad (hr : 10 ≤ r) {f : ℤ → ℝ} {G : ℝ → ℝ}
    (hi : Integrable G normal) (hg : ∀ x, 0 ≤ G x) (hf : ∀ j ∈ cells r, 0 ≤ f j)
    (he : ∀ j ∈ cells r, ∀ x ∈ bin r j, f j ≤ G x) :
    (1-2/r^3) * ∑ j ∈ cells r, wt r j * f j ≤ ∫ x, G x ∂normal := by
  rw [Finset.mul_sum]
  have hk (j : ℤ) (hj : j ∈ cells r) :
      (1-2/r^3) * (wt r j * f j) ≤ ∫ x in bin r j, G x ∂normal := by
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (bin_weight hr hj) (hf j hj)).trans
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hi.restrict (bin_meas _ _) (he j hj)
  apply (Finset.sum_le_sum hk).trans
  rw [← integral_biUnion_finset (cells r) (s := bin r) (fun i _ => bin_meas r i)
    (fun _ _ _ _ h => bin_disj hr h) (fun _ _ => hi.restrict)]
  exact setIntegral_le_integral hi (ae_of_all _ hg)


lemma cutoff_unit (hr : 10 ≤ r) : 1/r^3 ≤ 1/1000 := by
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [pow_le_pow_left₀ (by norm_num) hr 3])

lemma weighted_energy (hr : 10 ≤ r) :
    ∑ j ∈ cells r, wt r j * (vel r j)^2 ≤ 1 + 10/r^3 := by
  have hh : 0 < r := by linarith
  have hi := normal_sq_integrable.add (integrable_const (μ := normal) (3/r^3))
  have h := bin_quad hr (f := fun j => vel r j ^ 2) hi
    (by intro; simp only [Pi.add_apply]; positivity) (fun _ _ => sq_nonneg _)
    (fun j hj _ hx => by simpa only [Pi.add_apply,sub_le_iff_le_add'] using! (abs_le.mp (bin_sq hr hj hx)).2)
  simp only [Pi.add_apply] at h
  rw [integral_add normal_sq_integrable (integrable_const _),normal_second,integral_const,
    probReal_univ,one_smul] at h
  have hu := cutoff_unit hr
  have H : 0 < 1-2/r^3 := by linarith [show 2/r^3 = 2*(1/r^3) by ring]
  apply le_of_mul_le_mul_left (le_trans h _) H
  field_simp at hu ⊢
  linarith

end Gases.RingGas.Maxwell
