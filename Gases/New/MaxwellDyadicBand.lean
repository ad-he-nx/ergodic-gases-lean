module

public import Gases.New.MaxwellDyadicKernel

@[expose] public section
/-! A group of Bernoulli increments damps a whole frequency band [L,2L].
It costs bounded support and at most 64/L in added second moment. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {h L : ℝ}

lemma cosine_band {x : ℝ} (hx : x ∈ Icc (1/4) 1) : |cos x| ≤ exp (-1/100) := by
  have hh : 0 ≤ x := by linarith [hx.1]
  have h := _root_.abs_le.mp (cos_bound (x := x) (by rw [abs_of_nonneg hh];exact hx.2))
  rw [abs_of_nonneg hh] at h
  have hs : x^2 ≤ 1 := pow_le_one₀ hh hx.2
  have hu : x^4 ≤ x^2 := by nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg x)]
  apply le_trans _ (add_one_le_exp _)
  rw [_root_.abs_le]
  constructor <;> nlinarith [h.1,h.2,hx.1]

lemma choose_step (hh : 0 < h) (hl : 1 ≤ L) (hp : L*h ≤ 1/4) :
    ∃ d : ℤ, 1/(4*L) ≤ step h d ∧ step h d ≤ 1/(2*L) := by
  have ht : 0 < L := by linarith
  let d := ⌊1/(2*L)/h⌋
  have hu : (d:ℝ) ≤ 1/(2*L)/h := Int.floor_le _
  have hv : 1/(2*L)/h < d+1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hu
  rw [div_lt_iff₀ hh,add_mul,one_mul] at hv
  refine ⟨d,?_,hu⟩
  rw [step,div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hv
  linarith

lemma step_iterate (K : Kernel h) (d : ℤ) (m : ℕ) :
    ∃ U : Kernel h, U.radius = K.radius + m*|step h d| ∧
      U.energy = K.energy + m*step h d^2 ∧
      ∀ t, U.mode t = K.mode t * cos (t*step h d)^m := by
  induction m with
  | zero => exact ⟨K,by simp,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨U,hr,he,hc⟩ := ih
    refine ⟨U.split d,?_,?_,?_⟩
    · change U.radius + |step h d| = _
      rw [hr,Nat.cast_succ];ring
    · rw [Kernel.split_energy,he,Nat.cast_succ];ring
    · intro t;rw [Kernel.split_mode,hc,pow_succ,mul_assoc]

lemma band (K : Kernel h) (hh : 0 < h) (hl : 1 ≤ L) (hp : L*h ≤ 1/4) :
    ∃ U : Kernel h, U.radius ≤ K.radius + 128 ∧
      U.energy ≤ K.energy + 64/L ∧
      (∀ t, |U.mode t| ≤ |K.mode t|) ∧
      ∀ t ∈ Icc L (2*L), |U.mode t| ≤ exp (-t) := by
  have ht : 0 < L := by linarith
  obtain ⟨d,hd,hd'⟩ := choose_step hh hl hp
  let m := ⌊256*L⌋₊
  have hm : (m:ℝ) ≤ 256*L := Nat.floor_le (by positivity)
  have hn : 255*L ≤ m := by linarith [show 256*L < m+1 from Nat.lt_floor_add_one _]
  have hs := le_trans (by positivity : 0 ≤ 1/(4*L)) hd
  obtain ⟨U,hr,he,hc⟩ := step_iterate K d m
  refine ⟨U,?_,?_,?_,?_⟩
  · rw [hr,abs_of_nonneg hs]
    apply add_le_add le_rfl
    apply (mul_le_mul hm hd' hs (by positivity)).trans_eq
    field_simp
    ring
  · rw [he]
    apply add_le_add le_rfl
    apply (mul_le_mul hm (pow_le_pow_left₀ hs hd' 2) (sq_nonneg _) (by positivity)).trans_eq
    field_simp
    ring
  · intro t
    rw [hc,abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))
  intro t ht'
  have hu : t*step h d ∈ Icc (1/4) 1 := by
    constructor
    · apply le_trans _ (mul_le_mul ht'.1 hd (by positivity) (by linarith [ht'.1]))
      field_simp; exact le_rfl
    · apply (mul_le_mul ht'.2 hd' hs (by positivity)).trans
      field_simp; exact le_rfl
  rw [hc,abs_mul,abs_pow]
  apply (mul_le_of_le_one_left (by positivity) (K.mode_le _)).trans
  apply (pow_le_pow_left₀ (abs_nonneg _) (cosine_band hu) m).trans
  rw [← Real.exp_nat_mul,exp_le_exp]
  linarith [ht'.2]

end Gases.RingGas.Maxwell.Dyadic
