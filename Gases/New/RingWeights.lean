module

public import Gases.New.RingDamping

@[expose] public section
/-! Effective positive quadrature for the force. The velocity distribution of a
simple random walk has a closed-form Fourier transform. We use its probabilities
as *angular amplitudes* and round the numbers of particles separately. -/

noncomputable section
namespace Gases.RingGas
open Real Set Finset

lemma cos_gaussian {x : ℝ} (hx : x ∈ Icc 0 (π/2)) :
    0 ≤ cos x ∧ cos x ≤ exp (-(x^2/2)) := by
  let I := Icc (0:ℝ) (π/2)
  have hz : (0:ℝ) ∈ I := ⟨le_rfl,pi_div_two_pos.le⟩
  have hd (t : ℝ) : HasDerivAt (fun u => u*cos u - sin u) (-t*sin t) t := by
    convert! (((hasDerivAt_id' t).mul (hasDerivAt_cos t)).sub (hasDerivAt_sin t)) using 1
    ring
  have ha : AntitoneOn (fun u => u*cos u - sin u) I := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t ht
    have hm : t ∈ I := interior_subset ht
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.1)
      (sin_nonneg_of_nonneg_of_le_pi hm.1 (by linarith [hm.2,pi_pos]))
  have he (t : ℝ) : HasDerivAt (fun u => exp (u^2/2)*cos u)
      (exp (t^2/2)*(t*cos t - sin t)) t := by
    convert! ((((hasDerivAt_id' t).pow 2).div_const 2).exp.mul (hasDerivAt_cos t)) using 1
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
    ring
  have hb : AntitoneOn (fun u => exp (u^2/2)*cos u) I := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (he t).continuousAt.continuousWithinAt)
      (fun t _ => (he t).hasDerivWithinAt) ?_
    intro t ht
    have hm : t ∈ I := interior_subset ht
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (by simpa using! ha hz hm hm.1)
  refine ⟨cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hx.1,hx.2⟩,?_⟩
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  simpa using! hb hz hx hx.1

def stepVal (m j : ℕ) : ℝ := 2*j - (m:ℝ)

structure Walk (m : ℕ) (p : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  tail : ∀ i, m < i → p i = 0
  total : ∑ j ∈ range (m+1), p j = 1
  square : ∑ j ∈ range (m+1), p j * stepVal m j ^ 2 = m
  transform : ∀ s θ, ∑ j ∈ range (m+1), p j * cos (s * stepVal m j + θ) =
    cos s ^ m * cos θ

def next (p : ℕ → ℝ) (j : ℕ) :=
  (p j + if j = 0 then 0 else p (j-1))/2

lemma next_sum {p : ℕ → ℝ} {m : ℕ} (h : Walk m p) (f : ℝ → ℝ) :
    ∑ j ∈ range (m+2), next p j * f (stepVal (m+1) j) =
       ∑ j ∈ range (m+1), p j * ((f (stepVal m j - 1) + f (stepVal m j + 1))/2) := by
  have h1 (j : ℕ) : stepVal (m+1) j = stepVal m j - 1 := by
    simp only [stepVal,Nat.cast_add,Nat.cast_one]; ring
  have h2 (j : ℕ) : stepVal (m+1) (j+1) = stepVal m j + 1 := by
    simp only [stepVal,Nat.cast_add,Nat.cast_one]; ring
  simp only [next,add_div,add_mul,sum_add_distrib]
  rw [sum_range_succ, h.tail (m+1) (by omega),sum_range_succ' (n := m+1)]
  simp only [↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel,zero_div,zero_mul,add_zero,h2,h1,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

lemma walk_next {p : ℕ → ℝ} {m : ℕ} (h : Walk m p) : Walk (m+1) (next p) := by
  constructor
  · intro j
    exact div_nonneg (add_nonneg (h.pos _) (by split; exact le_rfl; exact h.pos _)) (by norm_num)
  · intro i hi
    simp [next,h.tail i (by omega),h.tail (i-1) (by omega),show i ≠ 0 by omega]
  · simpa [h.total,show ((1:ℝ)+1)/2=1 by norm_num] using! next_sum h (fun _ => 1)
  · have he (u : ℝ) : ((u-1)^2+(u+1)^2)/2 = u^2+1 := by ring
    rw [next_sum h (fun u => u^2)]
    simp only [he,mul_add,mul_one,sum_add_distrib,h.square,h.total,Nat.cast_add,Nat.cast_one]
  · intro s θ
    rw [next_sum h (fun u => cos (s*u+θ))]
    have e (u : ℝ) : (cos (s*(u-1)+θ) + cos (s*(u+1)+θ))/2 = cos (s*u+θ)*cos s := by
      rw [show s*(u-1)+θ = (s*u+θ)-s by ring, show s*(u+1)+θ = (s*u+θ)+s by ring,
        cos_sub,cos_add (s*u+θ) s]
      ring
    simp only [e,← mul_assoc,← sum_mul,h.transform,pow_succ]
    ring

theorem walk_exists (m : ℕ) : ∃ p, Walk m p := by
  induction m with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0,?_⟩
    constructor
    · intro i; split <;> norm_num
    · intro i h; simp [h.ne']
    · simp
    · simp [stepVal]
    · simp [stepVal]
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨next p,walk_next hp⟩

lemma gaussian_envelope {m : ℕ} {b t : ℝ} (hb : 0 < b) (hb' : b^2 ≤ 2*m)
    (ht : t ∈ Icc 0 (π/2*b)) :
    0 ≤ cos (t/b)^m ∧ cos (t/b)^m ≤ 4 * exp (-t) := by
  have hc := cos_gaussian (x := t/b)
    ⟨div_nonneg ht.1 hb.le,(div_le_iff₀ hb).mpr ht.2⟩
  refine ⟨pow_nonneg hc.1 _, (pow_le_pow_left₀ hc.1 hc.2 m).trans ?_⟩
  have e : exp 1 ≤ 4 := by
    have h : exp (1/2) ≤ 2 := by
      have l := add_one_le_exp (-(1/2))
      rw [exp_neg] at l
      have l' : 1/2 ≤ 1 / exp (1/2) := by rw [one_div (exp (1/2))]; linarith
      linarith [(le_div_iff₀ (exp_pos _)).mp l']
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    exact (mul_le_mul h h (exp_pos _).le (by norm_num)).trans_eq (by norm_num)
  rw [← exp_nat_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (exp_pos (-t)).le)
  rw [← exp_add,exp_le_exp]
  have h1 : (t/b)^2 * b^2 = t^2 := by field_simp
  have h2 := mul_le_mul_of_nonneg_left hb' (sq_nonneg (t/b))
  linarith [sq_nonneg (t-2)]

end Gases.RingGas
