module

public import Gases.New.MaxwellReader
public import Gases.New.MaxwellAccept

@[expose] public section
/-! A deterministic quota at each terminal cylinder. Rounding down
leaves a small remainder which can use any point of bounded velocity. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε T : ℝ} {μ : Measure Particle} {n : ℕ}

def quota (μ : Measure Particle) (n : ℕ) {r : ℝ} (i : Site r) :=
  ⌊(n:ℝ)*μ.real (region i)⌋₊
def unused (μ : Measure Particle) (n : ℕ) (r : ℝ) :=
  n - ∑ i : Site r, quota μ n i

lemma quota_lim (i : Site r) (μ : Measure Particle) (n : ℕ) :
    (quota μ n i:ℝ) ≤ n*μ.real (region i) ∧ n*μ.real (region i) ≤ quota μ n i + (1:ℝ) :=
  ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩

lemma region_mass [IsProbabilityMeasure μ] (hr : 10 ≤ r) :
    ∑ i : Site r, μ.real (region i) = μ.real (core r) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using!
    region_sum (integrable_const (μ := μ) (1:ℝ)) hr

lemma slots [IsProbabilityMeasure μ] (hr : 10 ≤ r) (n : ℕ) :
    ∑ i : Site r, quota μ n i ≤ n := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun i : Site r => fun _ => (quota_lim i μ n).1
  rw [← Finset.mul_sum,region_mass hr] at H
  have hu : μ.real (core r) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have h := H.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)
  exact_mod_cast h

lemma remaining (he : |ε| ≤ 1) (T : ℝ) (hr : 10 ≤ r) (n : ℕ) :
    (unused (freeLaw ε T) n r:ℝ) ≤ n*(7*moment₁₀/r^24) + 27*r^51 := by
  haveI := freeLaw_prob he T
  have hu := (readOne hr).tail hr he T
  simp only [setIntegral_const,smul_eq_mul,mul_one,
    measureReal_compl (core_meas _),probReal_univ] at hu
  have H := Finset.sum_le_sum (s := Finset.univ)
    fun i : Site r => fun _ => (quota_lim i (freeLaw ε T) n).2
  rw [← Finset.mul_sum,region_mass hr,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one] at H
  rw [unused,Nat.cast_sub (slots hr n),Nat.cast_sum]
  linarith [sites_card hr,mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (Nat.cast_nonneg (α := ℝ) n)]

structure Tags (μ : Measure Particle) (n : ℕ) (r : ℝ) where
  tag : Fin n → Option (Site r)
  count : ∀ f : Option (Site r) → ℝ, (∑ j, f (tag j)) =
    (∑ i : Site r, (quota μ n i:ℝ)*f (some i)) + (unused μ n r:ℝ)*f none
  live : ∀ j i, tag j = some i → 0 < quota μ n i

lemma choose_tags [IsProbabilityMeasure μ] (hr : 10 ≤ r) (n : ℕ) :
    Nonempty (Tags μ n r) := by
  let I := (Σ i : Site r, Fin (quota μ n i)) ⊕ Fin (unused μ n r)
  have he : Fintype.card (Fin n) = Fintype.card I := by
    unfold I
    rw [Fintype.card_sum]
    simp only [Fintype.card_fin,Fintype.card_sigma]
    rw [unused,Nat.add_sub_of_le (slots (μ := μ) hr n)]
  let e := Fintype.equivOfCardEq he
  let f : I → Option (Site r) := Sum.elim (fun x => some x.1) (fun _ => none)
  refine ⟨f ∘ e,?_,?_⟩
  · intro g
    rw [show (∑ j, g ((f ∘ e) j)) = ∑ j : I, g (f j) from e.sum_comp (g ∘ f)]
    simp [I,f,Fintype.sum_sigma,Fintype.sum_sum_type]
  · intro j i
    change f (e j) = some i → _
    rcases e j with ⟨k,q⟩|q
    · simp only [f,Sum.elim_inl,Option.some.injEq]
      rintro rfl
      exact Nat.zero_lt_of_lt q.isLt
    · simp [f]

def broad := {x : Particle | |x.2| ≤ 2}
lemma broad_meas : MeasurableSet broad := measurableSet_le (continuous_snd.abs.measurable) measurable_const
lemma broad_mass : 1/2 ≤ equilibrium.real broad := by
  have hv : (∫ x, x.2^2 ∂equilibrium) = 1 :=
    (velocity_integral (show Measurable (fun x : ℝ => x^2) by fun_prop)).trans normal_second
  have H := integral_mono ((integrable_const (4:ℝ)).indicator broad_meas.compl)
    velocity_sq_integrable (fun x => by
      by_cases hx : x ∈ broadᶜ
      · rw [indicator_of_mem hx]
        have hu : 2 < |x.2| := lt_of_not_ge hx
        nlinarith [sq_abs x.2]
      rw [indicator_of_notMem hx]
      exact sq_nonneg _)
  rw [integral_indicator_const _ broad_meas.compl,smul_eq_mul,measureReal_compl broad_meas,
    probReal_univ,hv] at H
  linarith

end Gases.RingGas.Maxwell
