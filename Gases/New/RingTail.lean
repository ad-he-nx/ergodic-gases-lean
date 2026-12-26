module

public import Gases.New.RingWeights

@[expose] public section
/-! A sub-Gaussian estimate lets us truncate the frequencies while retaining
the exact terminal zeros. -/
noncomputable section
namespace Gases.RingGas
open Real Set Finset
variable {r m : ℕ}

lemma walk_mgf (m : ℕ) :
    ∃ p, Walk m p ∧ ∀ t, ∑ j ∈ range (m+1), p j * cosh (t * stepVal m j) = cosh t ^ m := by
  induction m with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0,?_,by simp [stepVal]⟩
    constructor
    · intro i; split <;> norm_num
    · intro i h; simp [h.ne']
    · simp
    · simp [stepVal]
    · simp [stepVal]
  | succ m ih =>
    obtain ⟨p,hp,he⟩ := ih
    refine ⟨next p,walk_next hp,?_⟩
    intro t
    rw [next_sum hp (fun x => cosh (t*x))]
    have h (x : ℝ) : (cosh (t*(x-1)) + cosh (t*(x+1)))/2 = cosh (t*x)*cosh t := by
      rw [mul_sub,mul_add,mul_one,cosh_sub,cosh_add]; ring
    simp only [h,← mul_assoc,← sum_mul,he,pow_succ]

lemma cosh_bound {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp (x^2/2) := by
  have hasDerivAt_cosh (t : ℝ) : HasDerivAt cosh (sinh t) t := by
    rw [show cosh = _ from funext cosh_eq, sinh_eq]
    convert! (((hasDerivAt_exp t).add (hasDerivAt_id' t).neg.exp).div_const 2) using 1
    simp [sub_eq_add_neg]
  have hasDerivAt_sinh (t : ℝ) : HasDerivAt sinh (cosh t) t := by
    rw [show sinh = _ from funext sinh_eq, cosh_eq]
    convert! (((hasDerivAt_exp t).sub (hasDerivAt_id' t).neg.exp).div_const 2) using 1
    simp
  have hd (t : ℝ) : HasDerivAt (fun u => sinh u - u*cosh u) (-t*sinh t) t := by
    convert! ((hasDerivAt_sinh t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cosh t))) using 1
    ring
  have ha : AntitoneOn (fun u => sinh u - u*cosh u) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t ht
    have hm : 0 ≤ t := interior_subset ht
    have hs : 0 ≤ sinh t := by
      rw [sinh_eq]; exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_self hm))) (by norm_num)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) hs
  have he (t : ℝ) : HasDerivAt (fun u => exp (-(u^2/2))*cosh u)
      (exp (-(t^2/2))*(sinh t - t*cosh t)) t := by
    convert! ((((hasDerivAt_id' t).pow 2).div_const 2).neg.exp.mul (hasDerivAt_cosh t)) using 1
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,Pi.neg_apply]
    ring
  have hb : AntitoneOn (fun u => exp (-(u^2/2))*cosh u) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun t _ => (he t).continuousAt.continuousWithinAt)
      (fun t _ => (he t).hasDerivWithinAt) ?_
    intro t ht
    have hm : 0 ≤ t := interior_subset ht
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (by simpa using! ha (self_mem_Ici) hm hm)
  have he' : exp (-(x^2/2))*cosh x ≤ 1 := by simpa using! hb self_mem_Ici hx hx
  rwa [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one] at he'

def order (r : ℕ) := 2*r^4+1
def cutoff (r : ℕ) : ℝ := 8*(r:ℝ)^3
def frequency (r j : ℕ) : ℝ :=
  if |stepVal (order r) j| ≤ cutoff r then stepVal (order r) j else 1

lemma order_bound (hr : 1 ≤ r) :
    2*(r:ℝ)^4 ≤ order r ∧ (order r:ℝ) ≤ 3*(r:ℝ)^4 := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  simp only [order,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_one]
  constructor <;> linarith [one_le_pow₀ (n := 4) h]

lemma frequency_sq (r j : ℕ) : frequency r j ^ 2 ≤ stepVal (order r) j ^ 2 := by
  unfold frequency
  split
  · exact le_rfl
  · have h : (1:ℝ) ≤ |stepVal (order r) j| := by
      have hh : order r ≤ 2*j-1 ∧ 1 ≤ 2*j ∨ 2*j+1 ≤ order r := by
        unfold order; omega
      rw [le_abs]
      unfold stepVal
      rcases hh with h|h
      · left
        have h' : (order r:ℝ)+1 ≤ 2*j := by exact_mod_cast (show order r+1 ≤ 2*j by omega)
        linarith
      · right
        have h' : 2*(j:ℝ)+1 ≤ order r := by exact_mod_cast h
        linarith
    simpa [sq_abs] using! pow_le_pow_left₀ (by norm_num) h 2

lemma frequency_end (r j : ℕ) : cos (π/2 * frequency r j) = 0 := by
  unfold frequency
  split
  · have e : π/2 * stepVal (order r) j = π/2 + (((j : ℤ) - (r:ℤ)^4 - 1 : ℤ):ℝ)*π := by
      unfold stepVal order
      push_cast; ring
    rw [e,Real.cos_add_int_mul_pi,cos_pi_div_two,mul_zero]
  · simp

lemma mgf_tail (hr : 1 ≤ r) {p : ℕ → ℝ} (hp : Walk (order r) p)
    (he : ∀ t, ∑ j ∈ range (order r+1), p j * cosh (t * stepVal (order r) j) =
      cosh t ^ (order r)) (t θ : ℝ) :
    |(∑ j ∈ range (order r+1), p j * cos (t * frequency r j + θ)) -
      cos t ^ (order r) * cos θ| ≤ 4 * exp (-(6*(r:ℝ)^2)) := by
  have h : (0:ℝ) < r := Nat.cast_pos.mpr hr
  let u := (r:ℝ)⁻¹
  have hu : 0 < u := inv_pos.mpr h
  let c := 4 * exp (-(8*(r:ℝ)^2))
  have hc : 0 < c := by unfold c; positivity
  have bound (j : ℕ) :
      |p j * cos (t*frequency r j + θ) - p j * cos (t*stepVal (order r) j + θ)| ≤
        c*(p j * cosh (u*stepVal (order r) j)) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (hp.pos j),mul_left_comm c]
    apply mul_le_mul_of_nonneg_left _ (hp.pos j)
    by_cases hj : |stepVal (order r) j| ≤ cutoff r
    · simpa only [frequency,if_pos hj,sub_self,abs_zero] using!
        (mul_pos hc (cosh_pos (u*stepVal (order r) j))).le
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_cos_le_one _) (abs_cos_le_one _)).trans
    have hlarge : exp (8*(r:ℝ)^2) ≤ 2*cosh (u*stepVal (order r) j) := by
      have ha : 8*(r:ℝ)^2 ≤ |u*stepVal (order r) j| := by
        rw [abs_mul,abs_of_pos hu]
        apply le_trans _ (mul_le_mul_of_nonneg_left (le_of_not_ge hj) hu.le)
        unfold u cutoff
        field_simp; exact le_rfl
      apply (exp_le_exp.mpr ha).trans
      rw [cosh_eq]
      rcases abs_choice (u * stepVal (order r) j) with hh|hh
      · rw [hh]; linarith [exp_pos (-(u*stepVal (order r) j))]
      · rw [hh]; linarith [exp_pos (u*stepVal (order r) j)]
    unfold c
    rw [exp_neg,mul_assoc,inv_mul_eq_div,←mul_div_assoc,le_div_iff₀ (exp_pos _)]
    linarith
  rw [←hp.transform,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun j _ => bound j)).trans
  rw [← Finset.mul_sum,he]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cosh_pos _).le (cosh_bound hu.le) (order r)) hc.le).trans
  unfold c
  rw [←exp_nat_mul,mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_right (order_bound hr).2 (sq_nonneg u)
  have h2 : (r:ℝ)^4 * u^2 = (r:ℝ)^2 := by unfold u; field_simp
  nlinarith

end Gases.RingGas
