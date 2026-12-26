module

public import Gases.New.MaxwellLongScale

@[expose] public section
/-! Gaussian alias and cutoff errors with independent quadrature scales. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (g : Scale) {t : ℝ}

private lemma exp_tail {x : ℝ} (hx : g.R ≤ |x|) :
    bell x ≤ exp (-2*horizon g) * exp (-|x|) := by
  have h : 100 ≤ |x| := by linarith [g.largeR]
  rw [bell,← exp_add,exp_le_exp,horizon]
  nlinarith [sq_abs x,pow_le_pow_left₀ (Rp g).le hx 2]

private lemma tail (t : ℝ) :
    |(∑' j : ℤ, wt g j * cos (t*vel g j)) - profile g t| ≤ 3 * exp (-2*horizon g) := by
  apply (env_approx (cells g) (fun j => wt g j * cos (t*vel g j)) (mp g)
    (exp_pos (-2*horizon g)).le ?_).trans
  · rw [mul_comm]; gcongr; linarith [ml g]
  intro j hj
  rw [cell_iff g] at hj
  have hh := mp g
  rw [abs_mul,abs_of_pos (wtpos g j)]
  apply (mul_le_of_le_one_right (wtpos g j).le (abs_cos_le_one _)).trans
  have he := exp_tail g (not_le.mp hj).le
  rw [wt,gauss]
  apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (exp_pos _).le pref_le).trans he) hh.le).trans
  rw [envelope,vel,abs_mul,abs_of_pos hh,neg_mul (mesh g),mul_comm (mesh g) |(j:ℝ)|]
  exact le_of_eq (by ring)

private lemma aliases (ht : t ∈ Icc 0 (horizon g)) :
    |(∑' j : ℤ, bell (2*π/mesh g*j-t)) - bell t| ≤ 3 * exp (-2*horizon g) := by
  have H := env_approx ({0} : Finset ℤ) (fun j => bell (2*π/mesh g*j-t))
    one_pos (exp_pos (-2*horizon g)).le
  simp only [Finset.sum_singleton,Int.cast_zero,mul_zero,zero_sub,show bell (-t) = bell t by
    simp [bell],Finset.mem_singleton,one_mul] at H
  refine (H ?_).trans_eq (by ring)
  intro j hj
  have hj' : 1 ≤ |(j:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |j| by have := abs_pos.mpr hj; omega)
  have hd : 2*horizon g + 1 ≤ 2*π/mesh g := by
    rw [mesh,one_div,div_inv_eq_mul,mul_comm (2*π)]
    have he := mul_le_mul_of_nonneg_left Real.pi_gt_three.le
      (show 0 ≤ g.q*g.R^2 by have := qp g; positivity)
    unfold horizon
    nlinarith [mul_le_mul_of_nonneg_right (q1 g) (sq_nonneg g.R),g.largeR]
  have he : horizon g + |(j:ℝ)| ≤ |2*π/mesh g*j-t| := by
    have hu := abs_sub_abs_le_abs_sub (2*π/mesh g*j) t
    rw [abs_mul,abs_of_nonneg ht.1,abs_of_pos (by have := mp g; positivity : 0 < 2*π/mesh g)] at hu
    nlinarith [ht.2,large g,mul_le_mul_of_nonneg_right hd (abs_nonneg (j:ℝ))]
  rw [abs_of_pos (show 0 < bell _ from exp_pos _),envelope,neg_one_mul]
  have hx : g.R ≤ |2*π/mesh g*j-t| := by
    unfold horizon at he
    nlinarith [g.largeR]
  apply (exp_tail g hx).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [large g])) (exp_pos _).le

lemma profile_error (ht : t ∈ Icc 0 (horizon g)) :
    |profile g t - bell t| ≤ 6 * exp (-2*horizon g) := by
  have ht' := tail g t
  unfold wt vel at ht'
  rw [theta (mp g) t,abs_sub_comm] at ht'
  exact (abs_sub_le _ _ _).trans ((add_le_add ht' (aliases g ht)).trans_eq (by ring))



lemma profile_zero :
    |(∑ j ∈ cells g,wt g j)-1| ≤ 1/(g.q*g.R) := by
  have h := profile_error g (show (0:ℝ) ∈ Icc 0 (horizon g) from
    ⟨le_rfl,by linarith [large g]⟩)
  simp only [profile,zero_mul,cos_zero,mul_one,bell,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,neg_zero,zero_div,exp_zero] at h
  apply h.trans
  rw [show -2*horizon g = -horizon g + -horizon g by ring, Real.exp_add,← mul_assoc]
  have hu := (exp_end g).trans
    (one_div_le_one_div_of_le (mul_pos (qp g) (Rp g)) (rel g))
  exact (mul_le_of_le_one_left (exp_pos _).le (by linarith [tiny g])).trans hu

lemma profile_small (ht : t ∈ Icc 0 (horizon g)) :
    |profile g t| ≤ 5/2 * exp (-t) := by
  have hb : |bell t| ≤ 2 * exp (-t) := by
    rw [bell,abs_of_pos (exp_pos _)]
    have he : exp (1/2) ≤ 2 := by
      have h := Real.add_one_le_exp (-(1/2))
      rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)] at h
      linarith
    apply (exp_le_exp.mpr (show -t^2/2 ≤ 1/2 + -t by nlinarith [sq_nonneg (t-1)])).trans
    rw [exp_add]
    gcongr
  have h := profile_error g ht
  have he : 6*exp (-2*horizon g) ≤ 1/2 * exp (-t) := by
    have hu : 6*exp (-horizon g) ≤ 1/2 := by
      rw [Real.exp_neg,mul_inv_le_iff₀ (exp_pos _)]
      linarith [Real.add_one_le_exp (horizon g),large g]
    rw [show -2*horizon g = -horizon g + -horizon g by ring,exp_add,← mul_assoc]
    exact mul_le_mul hu (exp_le_exp.mpr (neg_le_neg ht.2)) (exp_pos _).le (by norm_num)
  linarith [abs_sub_abs_le_abs_sub (profile g t) (bell t)]

end Gases.RingGas.Maxwell.Long

