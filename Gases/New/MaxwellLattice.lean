module

public import Gases.New.MaxwellTheta

@[expose] public section
/-! Exponential alias and cutoff control up to the cube-root horizon. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r t : ℝ}

def mesh (r : ℝ) := 1/r^5
def vel (r : ℝ) (j : ℤ) := (j:ℝ)*mesh r
def cells (r : ℝ) := Finset.Icc (-⌊r^7⌋) ⌊r^7⌋
def wt (r : ℝ) (j : ℤ) := mesh r * gauss (vel r j)
def profile (r t : ℝ) := ∑ j ∈ cells r, wt r j * cos (t * vel r j)
def horizon (r : ℝ) := r^4/8

lemma mp (hr : 10 ≤ r) : 0 < mesh r := by have : 0 < r := (by linarith); exact div_pos one_pos (by positivity)
lemma ml (hr : 10 ≤ r) : mesh r ≤ 1 := by
  unfold mesh
  exact div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by have : 0 < r := (by linarith); positivity)
lemma wtpos (hr : 10 ≤ r) (j : ℤ) : 0 < wt r j := mul_pos (mp hr) (gauss_pos _)
lemma large (hr : 10 ≤ r) : 100 ≤ horizon r := by
  unfold horizon; linarith [pow_le_pow_left₀ (by norm_num) hr 4]
lemma cell_iff (hr : 10 ≤ r) (j : ℤ) : j ∈ cells r ↔ |vel r j| ≤ r^2 := by
  have hr' : 0 < r := by linarith
  rw [cells,Finset.mem_Icc,vel,abs_mul,abs_of_pos (mp hr),mesh,mul_one_div,
    div_le_iff₀ (by positivity),← pow_add,show 2+5=7 by rfl,abs_le,neg_le (a:=⌊r^7⌋),neg_le (a:=r^7),← Int.cast_neg,Int.le_floor,Int.le_floor]
lemma cell_card (hr : 10 ≤ r) : ((cells r).card:ℝ) ≤ 3*r^7 := by
  have hr' : 0 < r := by linarith
  rw [cells,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by have := Int.floor_nonneg.mpr (show 0 ≤ r^7 by positivity); omega)]
  push_cast
  linarith [Int.floor_le (r^7),one_le_pow₀ (show 1 ≤ r by linarith) (n:=7)]

private lemma exp_tail {x : ℝ} (hr : 10 ≤ r) (hx : r^2 ≤ |x|) :
    bell x ≤ exp (-2*horizon r) * exp (-|x|) := by
  have h : 100 ≤ |x| := by nlinarith
  rw [bell,← exp_add,exp_le_exp,horizon]
  nlinarith [sq_abs x,pow_le_pow_left₀ (sq_nonneg _) hx 2]

private lemma tail (hr : 10 ≤ r) (t : ℝ) :
    |(∑' j : ℤ, wt r j * cos (t*vel r j)) - profile r t| ≤ 3 * exp (-2*horizon r) := by
  apply (env_approx (cells r) (fun j => wt r j * cos (t*vel r j)) (mp hr)
    (exp_pos (-2*horizon r)).le ?_).trans
  · rw [mul_comm]; gcongr; linarith [ml hr]
  intro j hj
  rw [cell_iff hr] at hj
  have hh := mp hr
  rw [abs_mul,abs_of_pos (wtpos hr j)]
  apply (mul_le_of_le_one_right (wtpos hr j).le (abs_cos_le_one _)).trans
  have he := exp_tail hr (not_le.mp hj).le
  rw [wt,gauss]
  apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (exp_pos _).le pref_le).trans he) hh.le).trans
  rw [envelope,vel,abs_mul,abs_of_pos hh,neg_mul (mesh r),mul_comm (mesh r) |(j:ℝ)|]
  exact le_of_eq (by ring)

private lemma aliases (hr : 10 ≤ r) (ht : t ∈ Icc 0 (horizon r)) :
    |(∑' j : ℤ, bell (2*π/mesh r*j-t)) - bell t| ≤ 3 * exp (-2*horizon r) := by
  have H := env_approx ({0} : Finset ℤ) (fun j => bell (2*π/mesh r*j-t))
    one_pos (exp_pos (-2*horizon r)).le
  simp only [Finset.sum_singleton,Int.cast_zero,mul_zero,zero_sub,show bell (-t) = bell t by
    simp [bell],Finset.mem_singleton,one_mul] at H
  refine (H ?_).trans_eq (by ring)
  intro j hj
  have hj' : 1 ≤ |(j:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |j| by have := abs_pos.mpr hj; omega)
  have hr' : 0 < r := by linarith
  have hd : 2*horizon r + 1 ≤ 2*π/mesh r := by
    rw [mesh,one_div,div_inv_eq_mul,mul_comm (2*π)]
    have he := mul_le_mul_of_nonneg_left Real.pi_gt_three.le (show 0 ≤ r^5 by positivity)
    unfold horizon
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ r^4 by positivity),
      one_le_pow₀ (show 1 ≤ r by linarith) (n:=4)]
  have he : horizon r + |(j:ℝ)| ≤ |2*π/mesh r*j-t| := by
    have hu := abs_sub_abs_le_abs_sub (2*π/mesh r*j) t
    rw [abs_mul,abs_of_nonneg ht.1,abs_of_pos (by have := mp hr; positivity : 0 < 2*π/mesh r)] at hu
    nlinarith [ht.2,large hr,mul_le_mul_of_nonneg_right hd (abs_nonneg (j:ℝ))]
  rw [abs_of_pos (show 0 < bell _ from exp_pos _),envelope,neg_one_mul]
  have hx : r^2 ≤ |2*π/mesh r*j-t| := by
    unfold horizon at he
    nlinarith [sq_nonneg (r^2-5)]
  apply (exp_tail hr hx).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [large hr])) (exp_pos _).le

lemma profile_error (hr : 10 ≤ r) (ht : t ∈ Icc 0 (horizon r)) :
    |profile r t - bell t| ≤ 6 * exp (-2*horizon r) := by
  have ht' := tail hr t
  unfold wt vel at ht'
  rw [theta (mp hr) t,abs_sub_comm] at ht'
  exact (abs_sub_le _ _ _).trans ((add_le_add ht' (aliases hr ht)).trans_eq (by ring))


lemma cutoff_small (hr : 10 ≤ r) : exp (-horizon r) ≤ 8/r^4 := by
  have hm := large hr
  rw [Real.exp_neg,show 8/r^4 = (horizon r)⁻¹ by simp [horizon]]
  rw [← one_div,← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp (horizon r)])

lemma profile_zero (hr : 10 ≤ r) :
    |(∑ j ∈ cells r,wt r j)-1| ≤ 1/r^3 := by
  have h := profile_error hr (show (0:ℝ) ∈ Icc 0 (horizon r) from
    ⟨le_rfl,by linarith [large hr]⟩)
  simp only [profile,zero_mul,cos_zero,mul_one,bell,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,neg_zero,zero_div,exp_zero] at h
  have hh : 0 < r := by linarith
  apply h.trans
  rw [show -2*horizon r = -horizon r + -horizon r by ring, Real.exp_add]
  have h₁ := cutoff_small hr
  have hh' : 10^5 ≤ r^5 := pow_le_pow_left₀ (by norm_num) hr _
  apply (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (exp_pos _).le h₁)
    (by norm_num : (0:ℝ) ≤ 6)).trans
  field_simp
  linarith

lemma profile_small (hr : 10 ≤ r) (ht : t ∈ Icc 0 (horizon r)) :
    |profile r t| ≤ 5/2 * exp (-t) := by
  have hb : |bell t| ≤ 2 * exp (-t) := by
    rw [bell,abs_of_pos (exp_pos _)]
    have he : exp (1/2) ≤ 2 := by
      have h := Real.add_one_le_exp (-(1/2))
      rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)] at h
      linarith
    apply (exp_le_exp.mpr (show -t^2/2 ≤ 1/2 + -t by nlinarith [sq_nonneg (t-1)])).trans
    rw [exp_add]
    gcongr
  have h := profile_error hr ht
  have he : 6*exp (-2*horizon r) ≤ 1/2 * exp (-t) := by
    have hu : 6*exp (-horizon r) ≤ 1/2 := by
      rw [Real.exp_neg,mul_inv_le_iff₀ (exp_pos _)]
      linarith [Real.add_one_le_exp (horizon r),large hr]
    rw [show -2*horizon r = -horizon r + -horizon r by ring,exp_add,← mul_assoc]
    exact mul_le_mul hu (exp_le_exp.mpr (neg_le_neg ht.2)) (exp_pos _).le (by norm_num)
  linarith [abs_sub_abs_le_abs_sub (profile r t) (bell t)]

end Gases.RingGas.Maxwell
