module

public import Gases.New.MaxwellLongLattice

@[expose] public section
/-! Quadrature with velocity-squared error of order 1/(qR). -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (g : Scale) {j : ℤ}

def bin (j : ℤ) := Ico (vel g j) (vel g j + mesh g)
lemma bin_meas (j : ℤ) : MeasurableSet (bin g j) := measurableSet_Ico
lemma bin_disj : Pairwise (fun i j => Disjoint (bin g i) (bin g j)) := by
  have hm {i j : ℤ} (h : i < j) : Disjoint (bin g i) (bin g j) := by
    have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    have he := mul_le_mul_of_nonneg_right hu (mp g).le
    rw [add_mul,one_mul] at he
    exact disjoint_left.2 fun _ hx hy => not_lt.mpr (he.trans hy.1) hx.2
  intro i j h; exact (lt_or_gt_of_ne h).elim hm fun hh => (hm hh).symm

lemma bin_err {x : ℝ} (hx : x ∈ bin g j) :
    |vel g j - x| ≤ mesh g := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]

lemma bin_sq (hj : j ∈ cells g) {x : ℝ} (hx : x ∈ bin g j) :
    |vel g j ^ 2 - x ^ 2| ≤ 3/(g.q*g.R) := by
  have hh := Rp g
  have hq := qp g
  have hj' := (cell_iff g _).mp hj
  rw [sq_sub_sq,abs_mul,mul_comm]
  have hu : |vel g j + x| ≤ 3*g.R := by
    rw [abs_le]
    constructor <;> nlinarith [hx.1,hx.2,(abs_le.mp hj').1,(abs_le.mp hj').2,ml g,R1 g]
  apply (mul_le_mul (bin_err g hx) hu (abs_nonneg _) (mp g).le).trans_eq
  unfold mesh; field_simp

lemma bin_weight (hj : j ∈ cells g) :
    (1-2/(g.q*g.R))*wt g j ≤ normal.real (bin g j) := by
  rw [Measure.real,gaussianReal_apply_eq_integral 0 (one_ne_zero),ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _)),← gauss_eq]
  have hc : ∫ _ : ℝ in bin g j, (1-2/(g.q*g.R))*gauss (vel g j) = (1-2/(g.q*g.R))*wt g j := by
    rw [setIntegral_const,bin,Real.volume_real_Ico,add_sub_cancel_left,
      max_eq_left (mp g).le,smul_eq_mul,wt]
    ring
  rw [← hc]
  refine setIntegral_mono_on (integrableOn_const (by simp [bin,Real.volume_Ico]))
    (by rw [gauss_eq]; exact (integrable_gaussianPDFReal _ _).restrict)
    (bin_meas _ _) ?_
  intro x hx
  have hh := Rp g
  have hq := qp g
  have he : 1-2/(g.q*g.R) ≤ exp ((vel g j^2-x^2)/2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have h := (abs_le.mp (bin_sq g hj hx)).1
    field_simp at h ⊢
    linarith
  apply (mul_le_mul_of_nonneg_right he (gauss_pos _).le).trans_eq
  rw [gauss,gauss,bell,bell,mul_left_comm,← exp_add]
  congr 2
  ring

lemma bin_quad {f : ℤ → ℝ} {G : ℝ → ℝ}
    (hi : Integrable G normal) (hg : ∀ x, 0 ≤ G x) (hf : ∀ j ∈ cells g, 0 ≤ f j)
    (he : ∀ j ∈ cells g, ∀ x ∈ bin g j, f j ≤ G x) :
    (1-2/(g.q*g.R)) * ∑ j ∈ cells g, wt g j * f j ≤ ∫ x, G x ∂normal := by
  rw [Finset.mul_sum]
  have hk (j : ℤ) (hj : j ∈ cells g) :
      (1-2/(g.q*g.R)) * (wt g j * f j) ≤ ∫ x in bin g j, G x ∂normal := by
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (bin_weight g hj) (hf j hj)).trans
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hi.restrict (bin_meas _ _) (he j hj)
  apply (Finset.sum_le_sum hk).trans
  rw [← integral_biUnion_finset (cells g) (s := bin g) (fun i _ => bin_meas g i)
    (fun _ _ _ _ h => bin_disj g h) (fun _ _ => hi.restrict)]
  exact setIntegral_le_integral hi (ae_of_all _ hg)


lemma weighted_energy :
    ∑ j ∈ cells g, wt g j * (vel g j)^2 ≤ 1 + 10/(g.q*g.R) := by
  have hh := Rp g
  have hq := qp g
  have hi := normal_sq_integrable.add (integrable_const (μ := normal) (3/(g.q*g.R)))
  have h := bin_quad g (f := fun j => vel g j ^ 2) hi
    (by intro; simp only [Pi.add_apply]; positivity) (fun _ _ => sq_nonneg _)
    (fun j hj _ hx => by simpa only [Pi.add_apply,sub_le_iff_le_add'] using! (abs_le.mp (bin_sq g hj hx)).2)
  simp only [Pi.add_apply] at h
  rw [integral_add normal_sq_integrable (integrable_const _),normal_second,integral_const,
    probReal_univ,one_smul] at h
  have hu := tiny g
  have H : 0 < 1-2/(g.q*g.R) := by linarith [show 2/(g.q*g.R) = 2*(1/(g.q*g.R)) by ring]
  apply le_of_mul_le_mul_left (le_trans h _) H
  field_simp at hu ⊢
  linarith

end Gases.RingGas.Maxwell.Long

