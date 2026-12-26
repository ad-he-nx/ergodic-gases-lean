module

public import Gases.New.MaxwellTags

@[expose] public section
/-! The terminal prescription has probability at least e^(-4N) under
the unweighted Maxwellian product, including all label permutations. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε T : ℝ} {μ : Measure Particle} {n : ℕ}

def allowed : Option (Site r) → Set Particle
  | none => broad
  | some i => region i

lemma allowed_meas (i : Option (Site r)) : MeasurableSet (allowed i) := by
  cases i
  · exact broad_meas
  · exact region_meas _

def Tags.good (L : Tags μ n r) := accepted (allowed ∘ L.tag)
lemma Tags.good_meas (L : Tags μ n r) : MeasurableSet L.good :=
  accepted_meas (fun _ => allowed_meas _)

def fraction (μ : Measure Particle) (n : ℕ) {r : ℝ} : Option (Site r) → ℝ
  | none => 1/2
  | some i => (quota μ n i:ℝ)/(2*n)

lemma fraction_le (he : |ε| ≤ 1) (T : ℝ) (i : Option (Site r)) [NeZero n] :
    fraction (freeLaw ε T) n i ≤ equilibrium.real (allowed i) := by
  cases i with
  | none => exact broad_mass
  | some i =>
    have hn := size_pos n
    have hu := ENNReal.toReal_mono (show ((2:ℝ≥0∞) • equilibrium) (region i) ≠ ∞ by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) (freeLaw_le he T (region i))
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at hu
    change (freeLaw ε T).real (region i) ≤ 2*equilibrium.real (region i) at hu
    rw [fraction,allowed,div_le_iff₀ (by positivity)]
    linarith [(quota_lim i (freeLaw ε T) n).1,mul_le_mul_of_nonneg_left hu hn.le]

lemma Tags.fraction_pos [NeZero n] (L : Tags μ n r) (j : Fin n) :
    0 < fraction μ n (L.tag j) := by
  cases ht : L.tag j with
  | none => norm_num [fraction]
  | some i =>
    have hu : 0 < (quota μ n i:ℝ) := by exact_mod_cast L.live _ _ ht
    have hp := size_pos n
    rw [fraction]
    positivity

lemma site_load (μ : Measure Particle) (n : ℕ) (x : Particle) (r : ℝ) :
    (∑ i : Site r, (quota μ n i:ℝ) * (region i).indicator
      (fun _ => ((quota μ n i:ℝ)/(2*n))⁻¹) x) ≤ 2*n := by
  by_cases hx : ∃ i : Site r, x ∈ region i
  · obtain ⟨i,hi⟩ := hx
    rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem hi]
      by_cases h : quota μ n i = 0
      · simp [h]
      have hp : (quota μ n i:ℝ) ≠ 0 := by exact_mod_cast h
      rw [inv_div,mul_div_cancel₀ _ hp]
    · intro j _ hj
      rw [indicator_of_notMem (show x ∉ region j from fun he =>
        disjoint_left.mp (region_disjoint hj) he hi),mul_zero]
    · simp
  push Not at hx
  simp [hx]

lemma Tags.density_bound (L : Tags μ n r) (x : Particle) :
    ∑ i, scoreCell (allowed ∘ L.tag) (fraction μ n ∘ L.tag) i x ≤ 4*n := by
  let f (z : Option (Site r)) :=
    (allowed z).indicator (fun _ => (fraction μ n z)⁻¹) x
  change (∑ i, f (L.tag i)) ≤ _
  rw [L.count f]
  have hu : f none ≤ 2 := by
    by_cases h : x ∈ broad <;> norm_num [f,allowed,fraction,h]
  have he : (unused μ n r:ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n _)
  have hs : ∑ i : Site r, (quota μ n i:ℝ)*f (some i) ≤ 2*n :=
    site_load μ n x r
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (unused μ n r))]

lemma Tags.good_size [NeZero n] (he : |ε| ≤ 1) (L : Tags (freeLaw ε T) n r) :
    ENNReal.ofReal (exp (-4*n)) ≤ Measure.pi (fun _ : Fin n => equilibrium) L.good :=
  accepted_lower (fun _ => allowed_meas _) L.fraction_pos
    (fun _ => fraction_le he _ _) L.density_bound

end Gases.RingGas.Maxwell
