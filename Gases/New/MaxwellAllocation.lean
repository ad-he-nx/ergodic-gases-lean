module

public import Gases.New.MaxwellPartition

@[expose] public section
/-! Explicit row weights for a coupling. In each occupied cell we can place
a fraction β of every empirical atom inside that cell provided that
β times its empirical frequency is at most its Maxwellian mass. The common
residual mixture fills the remaining mass of every cell exactly. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology
variable {n : ℕ} {β : ℝ} {F : Grid} {p : Gas n}

def Fits (F : Grid) (p : Gas n) (β : ℝ) :=
  ∀ y ∈ F.range, β * count F p y ≤ mass F y

lemma eventually_fits (F : Grid) (hb : β < 1) :
    ∀ᵐ ω ∂series, ∀ᶠ n in atTop, Fits F (draw n ω) β := by
  have he (y : Particle) : ∀ᵐ ω ∂series,
      ∀ᶠ n in atTop, β * count F (draw n ω) y ≤ mass F y := by
    rcases (mass_nn F y).eq_or_lt with hz|hp
    · filter_upwards [count_null F y hz.symm] with ω hω
      exact Eventually.of_forall fun n => by rw [hω,mul_zero,hz]
    · filter_upwards [count_lln F y] with ω hω
      exact (((hω.const_mul β).eventually
        (gt_mem_nhds (show β * mass F y < mass F y from mul_lt_of_lt_one_left hp hb)))).mono
        fun _ h => le_of_lt h
  filter_upwards [ae_all_iff.mpr (fun y : F.range => he y)] with ω hω
  have hh := eventually_all.mpr hω
  exact hh.mono fun _ h y hy => h ⟨y,hy⟩

def portion (F : Grid) (p : Gas n) (β : ℝ) (i : Fin n) (y : Particle) : ℝ :=
  β * flag F y (label p i) + (mass F y - β * count F p y)

def coefficient (F : Grid) (p : Gas n) (β : ℝ) (i : Fin n) (y : Particle) : ℝ :=
  portion F p β i y / mass F y

lemma portion_ge (hp : Fits F p β) (i : Fin n) {y : Particle} (hy : y ∈ F.range) :
    β * flag F y (label p i) ≤ portion F p β i y :=
  le_add_of_nonneg_right (sub_nonneg.mpr (hp y hy))

lemma portion_nn (hp : Fits F p β) (hb : 0 ≤ β) (i : Fin n) {y : Particle}
    (hy : y ∈ F.range) : 0 ≤ portion F p β i y :=
  (mul_nonneg hb (flag_nn _ _ _)).trans (portion_ge hp i hy)

lemma coef_nn (hp : Fits F p β) (hb : 0 ≤ β) (i : Fin n) {y : Particle}
    (hy : y ∈ F.range) : 0 ≤ coefficient F p β i y :=
  div_nonneg (portion_nn hp hb i hy) (mass_nn _ _)

lemma portion_sum [NeZero n] (F : Grid) (p : Gas n) (β : ℝ) (i : Fin n) :
    ∑ y ∈ F.range, portion F p β i y = 1 := by
  simp only [portion,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    flag_sum,mass_sum,count_sum]
  ring

lemma portion_total [NeZero n] (F : Grid) (p : Gas n) (β : ℝ) (y : Particle) :
    ∑ i, portion F p β i y = n * mass F y := by
  have he : n*count F p y = ∑ i, flag F y (label p i) := avg_spec _
  simp only [portion,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  rw [←he]; ring

lemma coef_eq [NeZero n] (hp : Fits F p β) (hb : 0 ≤ β) (i : Fin n) {y : Particle}
    (hy : y ∈ F.range) :
    coefficient F p β i y * mass F y = portion F p β i y := by
  by_cases h : mass F y = 0
  · have hh : portion F p β i y ≤ n * mass F y := by
      rw [←portion_total F p β]
      exact Finset.single_le_sum (fun j _ => portion_nn hp hb j hy) (Finset.mem_univ _)
    rw [h,mul_zero] at hh ⊢
    exact le_antisymm (portion_nn hp hb i hy) hh
  exact div_mul_cancel₀ _ h

def segment (F : Grid) (p : Gas n) (β : ℝ) (i : Fin n) (y : Particle) :=
  ENNReal.ofReal (coefficient F p β i y) • equilibrium.restrict (cell F y)

def mixture (F : Grid) (p : Gas n) (β : ℝ) (i : Fin n) :=
  ∑ y ∈ F.range, segment F p β i y

lemma segment_cell [NeZero n] (hp : Fits F p β) (hb : 0 ≤ β) (i : Fin n) {y : Particle}
    (hy : y ∈ F.range) {S : Set Particle} (hs : cell F y ⊆ S) :
    segment F p β i y S = ENNReal.ofReal (portion F p β i y) := by
  have he : equilibrium (cell F y) = ENNReal.ofReal (mass F y) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [segment,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' (cell_meas _ _),
    inter_eq_right.mpr hs,he,←ENNReal.ofReal_mul (coef_nn hp hb i hy),coef_eq hp hb i hy]

lemma mixture_prob [NeZero n] (hp : Fits F p β) (hb : 0 ≤ β) (i : Fin n) :
    IsProbabilityMeasure (mixture F p β i) := by
  rw [isProbabilityMeasure_iff,mixture,Measure.finsetSum_apply]
  have h := Finset.sum_congr (s₁ := F.range) rfl (fun y hy =>
    segment_cell hp hb i hy (subset_univ _))
  rw [h,←ENNReal.ofReal_sum_of_nonneg (fun _ hy => portion_nn hp hb i hy),
    portion_sum,ENNReal.ofReal_one]

lemma mixture_sum [NeZero n] (hp : Fits F p β) (hb : 0 ≤ β) :
    ∑ i, mixture F p β i = (n:ℝ≥0∞) • equilibrium := by
  have h (y : Particle) (hy : y ∈ F.range) :
      ∑ i, segment F p β i y = (n:ℝ≥0∞) • equilibrium.restrict (cell F y) := by
    by_cases hz : mass F y = 0
    · have h0 := Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff
        (measure_ne_top equilibrium (cell F y))).mp hz)
      simp [segment,h0]
    simp only [segment,←Finset.sum_smul]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => coef_nn hp hb i hy)]
    simp only [coefficient,←Finset.sum_div,portion_total,mul_div_cancel_right₀ _ hz,
      ENNReal.ofReal_natCast]
  unfold mixture
  rw [Finset.sum_comm,Finset.sum_congr rfl h,←Finset.smul_sum,cell_split]

def allocate [NeZero n] (hp : Fits F p β) (hb : 0 ≤ β) : Transport n equilibrium where
  row := mixture F p β
  prob := mixture_prob hp hb
  total := mixture_sum hp hb

end Gases.RingGas.Maxwell
