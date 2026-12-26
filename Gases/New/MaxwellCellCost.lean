module

public import Gases.New.MaxwellQuotas

@[expose] public section
/-! Quadrature for every successful assignment, uniformly over Lipschitz
observables and including the empirical kinetic energy. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε T : ℝ} {μ : Measure Particle} {n : ℕ} {f : Particle → ℝ}

def bench (μ : Measure Particle) (f : Particle → ℝ) : Option (Site r) → ℝ
  | none => 0
  | some i => (∫ x in region i, f x ∂μ) / μ.real (region i)

lemma abs_panel [IsProbabilityMeasure μ] {B : ℝ} (i : Site r)
    (hb : ∀ x ∈ region i, |f x| ≤ B) :
    |∫ x in region i, f x ∂μ| ≤ B * μ.real (region i) := by
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := μ.restrict (region i)) (f := f) (C := B)
    ((ae_restrict_mem (region_meas i)).mono fun x hx => by simpa using! hb _ hx)
  simpa only [measureReal_restrict_apply_univ] using! h

lemma bench_eq [IsProbabilityMeasure μ] (i : Site r) :
    μ.real (region i) * bench μ f (some i) = ∫ x in region i, f x ∂μ := by
  rw [bench]
  by_cases h : μ.real (region i) = 0
  · have hh := Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff
      (measure_ne_top μ (region i))).mp h)
    simp [hh]
  rw [mul_div_cancel₀ _ h]

lemma Reader.bench_bound [IsProbabilityMeasure μ] (hr : 10 ≤ r) (hf : Reader r f)
    (i : Site r) : |bench μ f (some i)| ≤ 2*r^6 := by
  rw [bench,abs_div,abs_of_nonneg measureReal_nonneg]
  by_cases h : μ.real (region i) = 0
  · rw [h,div_zero]; positivity
  exact (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))).mpr
    (abs_panel i (fun x hx => hf.cap hr hx.1))

lemma Reader.bench_err [IsProbabilityMeasure μ] (hf : Reader r f) (hi : Integrable f μ)
    (i : Site r) (hp : 0 < μ.real (region i)) {x : Particle} (hx : x ∈ region i) :
    |f x - bench μ f (some i)| ≤ 2/r^21 := by
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,mul_comm (bench _ _ _),bench_eq,
    mul_comm (f x),← smul_eq_mul,← setIntegral_const,← integral_sub (integrable_const _) hi.restrict]
  exact abs_panel i (fun y hy => hf.local_eq i x y hx hy)

lemma Reader.bench_sum [IsProbabilityMeasure μ] (hr : 10 ≤ r) (hf : Reader r f)
    (hi : Integrable f μ) (L : Tags μ n r) :
    |(∑ j, bench μ f (L.tag j)) - n * (∫ x in core r, f x ∂μ)| ≤ 54*r^57 := by
  have hh : 0 < r := by linarith
  rw [L.count (bench μ f),show bench μ f (none : Option (Site r))=0 from rfl,
    mul_zero,add_zero,← region_sum hi hr,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ : Site r, 2*r^6)
  · apply Finset.sum_le_sum
    intro i _
    rw [← bench_eq i,← mul_assoc,←sub_mul,abs_mul]
    have h : |(quota μ n i:ℝ)-n*μ.real (region i)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(quota_lim i μ n).1,(quota_lim i μ n).2]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (hf.bench_bound hr _)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (sites_card hr) (by positivity : 0 ≤ 2*r^6)).trans_eq
  ring

lemma Reader.read_sum [IsProbabilityMeasure μ] (hr : 10 ≤ r) (hf : Reader r f)
    (hi : Integrable f μ) (L : Tags μ n r) {z : Fin n → Particle} (hz : z ∈ L.good) :
    |(∑ j, f (z j)) - n * (∫ x in core r, f x ∂μ)| ≤
      n*(2/r^21) + unused μ n r*10 + 54*r^57 := by
  obtain ⟨σ,hσ⟩ := hz
  have hu : 0 ≤ 2/r^21 := by have : 0 < r := (by linarith); positivity
  let penalty : Option (Site r) → ℝ := fun o => Option.elim o 10 (fun _ => 0)
  have he (j : Fin n) : |f (z j) - bench μ f (L.tag (σ j))| ≤
      2/r^21 + penalty (L.tag (σ j)) := by
    have H : z j ∈ allowed (L.tag (σ j)) := hσ j
    cases ht : L.tag (σ j) with
    | none =>
      rw [ht] at H
      have hv : |(z j).2| ≤ 2 := H
      change |f (z j)-0| ≤ 2/r^21 + 10
      rw [sub_zero]
      nlinarith [hf.growth (z j),sq_abs (z j).2,pow_le_pow_left₀ (abs_nonneg _) hv 2]
    | some i =>
      rw [ht] at H
      have hp : 0 < μ.real (region i) := by
        by_contra! h
        have h₀ : 0 < (quota μ n i:ℝ) := by exact_mod_cast L.live _ _ ht
        exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h))
          (h₀.trans_le (quota_lim i μ n).1)
      change |f (z j) - bench μ f (some i)| ≤ 2/r^21+0
      rw [add_zero]
      exact hf.bench_err hi i hp H
  apply (abs_sub_le _ (∑ j, bench μ f (L.tag j)) _).trans
  refine add_le_add ?_ (hf.bench_sum hr hi L)
  rw [← Equiv.sum_comp σ (fun j => bench μ f (L.tag j)),←Finset.sum_sub_distrib]
  apply ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => he j))).trans_eq
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Equiv.sum_comp σ (fun j => penalty (L.tag j)),L.count penalty]
  simp [penalty]

end Gases.RingGas.Maxwell
