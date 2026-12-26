module

public import Gases.Models

public import Gases.New.RingFlow

@[expose] public section
/-! Spatial modes expressed using real projections. Bounds at every phase are
equivalent to bounds on the modulus. The empirical energy formula is exact. -/
noncomputable section
namespace Gases.RingGas
open Real Set
variable {n : ℕ} {κ : ℝ}

lemma power_eq (x : Vec n) (k : ℝ) :
    power x k = (n:ℝ)⁻¹ * ∑ i, ((n:ℝ)⁻¹ * ∑ j, cos (k * (x i - x j))) := by
  have E (u : ℝ) : cos (u + -(π/2)) = sin u := by simp [cos_add]
  simp only [power,mode,E,add_zero,mul_sub,cos_sub,Finset.sum_add_distrib,
    ← Finset.mul_sum,←Finset.sum_mul]
  ring

theorem potential_modes [NeZero n] (κ : ℝ) (x : Vec n) :
    potential κ x = n * κ * contrast x / 2 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold contrast
  rw [power_eq,power_eq]
  simp only [potential,W,one_mul,← Finset.mul_sum,Finset.sum_sub_distrib]
  field_simp

lemma acc_modes (κ : ℝ) (x : Vec n) (i : Fin n) :
    acc κ x i = κ * (2 * mode x 2 (π/2-2*x i) - mode x 1 (π/2-x i)) := by
  have e (k u : ℝ) : cos (k*u + (π/2-k*x i)) = sin (k*(x i-u)) := by
    rw [show k*u + (π/2-k*x i) = π/2 - k*(x i-u) by ring,cos_pi_div_two_sub]
  rw [show π/2-x i = π/2-1*x i by ring]
  simp only [acc,K,mode,e,← Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [one_mul]
  ring

lemma acc_modes_bound (κ : ℝ) (x : Vec n) {a b : ℝ} (ha : ∀ θ, |mode x 1 θ| ≤ a)
    (hb : ∀ θ, |mode x 2 θ| ≤ b) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    ‖acc κ x‖ ≤ |κ| * (2*b+a) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,acc_modes,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add (by gcongr; exact hb _) (ha _)

lemma mode_lip [NeZero n] (x y : Vec n) (k θ : ℝ) :
    |mode x k θ - mode y k θ| ≤ |k| * ‖x-y‖ := by
  rw [mode,mode,←mul_sub,←Finset.sum_sub_distrib]
  apply mean_bound
  intro i
  apply (abs_cos_sub_cos_le _ _).trans
  rw [add_sub_add_right_eq_sub,←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_coord (x-y) i) (abs_nonneg _)

lemma power_bound [NeZero n] (x : Vec n) (k : ℝ) : power x k ∈ Icc (0:ℝ) 1 := by
  refine ⟨by unfold power; positivity,?_⟩
  rw [power_eq]
  apply (le_abs_self _).trans
  exact mean_bound fun i => mean_bound fun j => abs_cos_le_one _

lemma contrast_bound [NeZero n] (x : Vec n) : |contrast x| ≤ 1 := by
  obtain ⟨h0,h1⟩ := power_bound x 1
  obtain ⟨h2,h3⟩ := power_bound x 2
  rw [contrast,abs_le]
  constructor <;> linarith

lemma available_bound [NeZero n] (hk : Small κ) (x : Vec n) :
    available κ x ∈ Icc (1-κ) (1+κ) := by
  have h := abs_le.mp (contrast_bound x)
  have he := mul_le_mul_of_nonneg_left h.1 hk.1.le
  have hf := mul_le_mul_of_nonneg_left h.2 hk.1.le
  unfold available
  exact ⟨by linarith, by linarith⟩

lemma available_pos [NeZero n] (hk : Small κ) (x : Vec n) : 0 < available κ x := by
  linarith [hk.2,(available_bound hk x).1]

theorem shell_iff [NeZero n] (κ : ℝ) (x v : Vec n) :
    (x,v) ∈ shell κ n ↔ (∑ i, v i) = 0 ∧ (∑ i, (v i)^2) = n * available κ x := by
  simp only [shell,Set.mem_setOf,energy,momentum,potential_modes,available]
  constructor <;> intro h <;> exact ⟨h.1,by linarith [h.2]⟩

lemma shell_speed_pos [NeZero n] (hk : Small κ) {x v : Vec n} (hp : (x,v) ∈ shell κ n) :
    0 < ∑ i, (v i)^2 := by
  rw [((shell_iff _ _ _).mp hp).2]
  exact mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (available_pos hk _)

/- Projection of a velocity direction on the unit sphere of the zero-sum subspace. -/

theorem projectV_mem [NeZero n] (hk : Small κ) (x a : Vec n)
    (hz : (∑ i, a i) = 0) (hn : (∑ i, (a i)^2) = 1) :
    (x,projectV κ x a) ∈ shell κ n := by
  rw [shell_iff]
  have hpos : 0 ≤ (n:ℝ) * available κ x := mul_nonneg (by positivity) (available_pos hk _).le
  simp only [projectV,← Finset.mul_sum,hz,mul_zero,mul_pow,Real.sq_sqrt hpos,hn,mul_one,and_self]

theorem accessible (hn : 2 ≤ n) (hk : Small κ) (x : Vec n) : ∃ v, (x,v) ∈ shell κ n := by
  haveI : NeZero n := ⟨by omega⟩
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let a : Vec n := fun l => (if l = i then √(1/2) else 0) - (if l = j then √(1/2) else 0)
  refine ⟨projectV κ x a,projectV_mem hk _ _ ?_ ?_⟩
  · simp [a,Finset.sum_sub_distrib]
  have h (l : Fin n) : a l ^ 2 = (if l = i then (1:ℝ)/2 else 0) + (if l = j then (1:ℝ)/2 else 0) := by
    by_cases h : l = i
    · simp [a,h,hij]
    by_cases h' : l = j
    · simp [a,h',Ne.symm hij]
    simp [a,h,h']
  simp_rw [h]
  norm_num [Finset.sum_add_distrib]

end Gases.RingGas
