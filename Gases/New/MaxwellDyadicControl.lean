module

public import Gases.New.MaxwellDyadicTruncation

@[expose] public section
/-! Mass, second moment and mode estimates of the convolved lattice.
Time dephasing uses the original Gaussian at early times and the
Bernoulli bands on the rest of the window. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Design
variable {s : Design} (D : s.Noise)

lemma mass_le (s : Design) : s.base (fun _ => 1) ≤ 2 := by
  have ht := (_root_.abs_le.mp s.mass).2
  linarith [div_le_one_of_le₀ (by linarith [s.big] : 2 ≤ s.q) s.qp.le]

lemma Noise.mass : |D.sum (fun _ => 1) - 1| ≤ 2/s.q := by
  rw [D.convolution,D.K.const]
  exact s.mass

lemma Noise.second : D.sum (fun x => x^2) ≤ 1 + 11/s.q := by
  rw [D.energy]
  have hq := s.qp
  have hx : 0 ≤ D.K.energy := D.K.positive _ fun _ _ => sq_nonneg _
  have he := mul_le_mul s.mass_le D.var hx (by norm_num)
  apply (add_le_add s.second he).trans
  field_simp
  linarith [s.big]

lemma Noise.decay {t : ℝ} (ht : t ∈ Icc 0 s.T) :
    |D.sum (fun v => cos (t*v))| ≤ 3*exp (-t) := by
  rw [D.profile,abs_mul]
  rcases le_total t s.L with h|h
  · exact (mul_le_of_le_one_right (abs_nonneg _) (D.K.mode_le t)).trans
      (s.profile_low ⟨ht.1,h⟩)
  have he : |s.base (fun v => cos (t*v))| ≤ 3 := by
    apply le_trans _ (s.mass_le.trans (by norm_num : (2:ℝ) ≤ 3))
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_pos (Long.wtpos _ _),mul_one]
    exact mul_le_of_le_one_right (Long.wtpos _ _).le (abs_cos_le_one _)
  exact mul_le_mul he (D.damp t ⟨h,ht.2⟩) (abs_nonneg _) (by norm_num)

lemma Noise.first : D.K.avg (fun i => |step s.h i|) ≤ 1025/s.q := by
  have hq := s.qp
  have hi (x : ℝ) : |x| ≤ 1/s.q + s.q*x^2 := by
    field_simp
    nlinarith [sq_nonneg (s.q*|x|-1),sq_abs x,
      show s.q^2*|x|^2=s.q^2*x^2 by rw [sq_abs]]
  apply le_trans (D.K.mono (g := (fun _ => 1/s.q) + s.q • fun i => step s.h i ^ 2)
    fun i _ => hi _) _
  rw [map_add,map_smul,D.K.const,smul_eq_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left D.var hq.le)).trans_eq
  field_simp
  ring

lemma base_response (s : Design) (F : Probe) (t : ℝ) {a : ℝ} (ha : |a| ≤ 1)
    (ht : t ∈ Icc 0 s.T) :
    |s.base (response F a t) - target F| ≤ 130/s.q + 136/(1+t) := by
  have hh := Long.response_lattice s.g F t s.moment ht ha
  have hq := s.qp
  let G (j : ℤ) := Long.wt s.g j * response F a t (step s.h j)
  have he : |∑ j ∈ s.omitted, G j| ≤ 30/s.q := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ j ∈ s.omitted, 12/s.q*(Long.wt s.g j * (Long.vel s.g j)^2))
    · apply Finset.sum_le_sum
      intro j hj
      have hv : s.q ≤ |step s.h j| := (lt_of_not_ge
        (fun h => (Finset.mem_sdiff.mp hj).2 ((s.box_iff _ _).mpr h))).le
      unfold G
      rw [abs_mul,abs_of_pos (Long.wtpos _ _),mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (Long.wtpos _ _).le
      apply (response_bdd _ _ _ ha).trans
      change 10+2*|step s.h j| ≤ 12/s.q * (step s.h j)^2
      field_simp
      nlinarith [s.q1,mul_le_mul_of_nonneg_right hv (abs_nonneg (step s.h j)),sq_abs (step s.h j)]
    rw [← Finset.mul_sum]
    have h₁ := Finset.sum_le_sum_of_subset_of_nonneg
      (show s.omitted ⊆ Long.cells s.g from Finset.sdiff_subset)
      (fun j _ _ => mul_nonneg (Long.wtpos s.g j).le (sq_nonneg (Long.vel s.g j)))
    have h₂ : 1+10/(s.g.q*s.g.R) ≤ 2 := by
      linarith [Long.tiny s.g,show 10/(s.g.q*s.g.R) = 10*(1/(s.g.q*s.g.R)) by ring]
    apply (mul_le_mul_of_nonneg_left (h₁.trans ((Long.weighted_energy s.g).trans h₂))
      (by positivity : 0 ≤ 12/s.q)).trans
    field_simp
    norm_num
  have hu : |(s.base (response F a t) + ∑ j ∈ s.omitted, G j) - target F| ≤
      100/s.q + 136/(1+t) := by
    unfold G
    rw [s.base_add]
    exact hh
  rw [_root_.abs_le] at hu he ⊢
  constructor <;> linarith [show 130/s.q = 100/s.q+30/s.q by ring]

end Design
end Gases.RingGas.Maxwell.Dyadic
