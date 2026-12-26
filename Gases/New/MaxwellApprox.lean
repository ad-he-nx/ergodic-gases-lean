module

public import Gases.New.MaxwellDuality

@[expose] public section
/-! Approximation by equidistributed finite systems for any target
probability on the cylinder with finite first moment. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Approximation
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology
variable (μ : Measure Particle) [IsProbabilityMeasure μ]
local notation "samples" => Measure.infinitePi (fun _ : ℕ => μ)
lemma draw_eval (i : ℕ) : MeasurePreserving (fun ω : Sequence => ω i) samples μ :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => μ) _

lemma independent : iIndepFun (fun (i : ℕ) (ω : Sequence) => ω i) samples :=
  iIndepFun_infinitePi (P := fun _ => μ) (X := fun _ => id)
    (fun _ => measurable_id)

theorem empirical_lln {f : Particle → ℝ} (hm : Measurable f) (hi : Integrable f μ) :
    ∀ᵐ ω ∂samples, Tendsto (fun n => empirical f (draw n ω)) atTop
      (𝓝 (∫ p, f p ∂μ)) := by
  let X (i : ℕ) (ω : Sequence) := f (ω i)
  have he (i : ℕ) : (samples).map (X i) = μ.map f := by
    change (samples).map (f ∘ fun ω => ω i) = _
    rw [←Measure.map_map hm (draw_eval μ i).measurable,(draw_eval μ i).map_eq]
  have hx (i : ℕ) : Measurable (X i) := hm.comp (draw_eval μ i).measurable
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) samples samples :=
    ⟨(hx i).aemeasurable,(hx 0).aemeasurable,(he i).trans (he 0).symm⟩
  have hX : iIndepFun X samples := (independent μ).comp (fun _ => f) (fun _ => hm)
  have hi' : Integrable (X 0) samples :=
    ((draw_eval μ 0).integrable_comp hi.aestronglyMeasurable).mpr hi
  have h := strong_law_ae_real X hi' (fun _ _ hij => hX.indepFun hij) hid
  have hint : (∫ ω, X 0 ω ∂samples) = ∫ p, f p ∂μ := by
    have hh := integral_map (μ := samples) (draw_eval μ 0).measurable.aemeasurable
      (show AEStronglyMeasurable f _ from hm.aestronglyMeasurable)
    rw [(draw_eval μ 0).map_eq] at hh
    exact hh.symm
  rw [hint] at h
  filter_upwards [h] with ω hω
  apply hω.congr'
  exact Eventually.of_forall fun n => congrArg (· / (n:ℝ))
    (Fin.sum_univ_eq_sum_range (fun i => X i ω) n).symm

def mass (F : Grid) (y : Particle) := μ.real (cell F y)
omit [IsProbabilityMeasure μ] in
lemma mass_nn (F : Grid) (y : Particle) : 0 ≤ mass μ F y := ENNReal.toReal_nonneg
omit [IsProbabilityMeasure μ] in
lemma cell_split (F : Grid) :
    ∑ y ∈ F.range, μ.restrict (cell F y) = μ := by
  ext s hs
  rw [Measure.finsetSum_apply]
  have h := F.sum_range_measure_preimage_singleton (μ.restrict s)
  simp_rw [Measure.restrict_apply' hs,inter_comm _ s] at h
  simp only [Measure.restrict_apply hs,cell]
  simpa only [inter_univ] using! h

lemma mass_sum (F : Grid) : ∑ y ∈ F.range, mass μ F y = 1 := by
  unfold mass
  simp only [Measure.real_def]
  rw [←ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  unfold cell
  rw [F.sum_range_measure_preimage_singleton,measure_univ,ENNReal.toReal_one]

lemma count_lln (F : Grid) (y : Particle) :
    ∀ᵐ ω ∂samples, Tendsto (fun n => count F (draw n ω) y) atTop (𝓝 (mass μ F y)) := by
  have h := empirical_lln μ (measurable_one.indicator (cell_meas F y))
    ((integrable_const (1:ℝ)).indicator (cell_meas F y))
  rw [integral_indicator_one (cell_meas F y)] at h
  exact h

lemma count_null (F : Grid) (y : Particle) (h : mass μ F y = 0) :
    ∀ᵐ ω ∂samples, ∀ n, count F (draw n ω) y = 0 := by
  have hz : μ (cell F y) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  have he : ∀ᵐ ω ∂samples, ∀ i, ω i ∉ cell F y := by
    apply ae_all_iff.mpr
    intro i
    have h0 : ∀ᵐ x ∂μ, x ∉ cell F y := by
      rw [ae_iff]
      simpa using! hz
    exact (draw_eval μ i).quasiMeasurePreserving.ae h0
  filter_upwards [he] with ω hω
  intro n
  have H (i : Fin n) : flag F y (label (draw n ω) i) = 0 :=
    indicator_of_notMem (hω i) _
  simp [count,empirical,avg,H]
variable {n : ℕ} {β : ℝ} {F : Grid} {p : Gas n}

def Fits (F : Grid) (p : Gas n) (β : ℝ) :=
  ∀ y ∈ F.range, β * count F p y ≤ mass μ F y

lemma eventually_fits (F : Grid) (hb : β < 1) :
    ∀ᵐ ω ∂samples, ∀ᶠ n in atTop, Fits μ F (draw n ω) β := by
  have he (y : Particle) : ∀ᵐ ω ∂samples,
      ∀ᶠ n in atTop, β * count F (draw n ω) y ≤ mass μ F y := by
    rcases (mass_nn μ F y).eq_or_lt with hz|hp
    · filter_upwards [count_null μ F y hz.symm] with ω hω
      exact Eventually.of_forall fun n => by rw [hω,mul_zero,hz]
    · filter_upwards [count_lln μ F y] with ω hω
      exact (((hω.const_mul β).eventually
        (gt_mem_nhds (show β * mass μ F y < mass μ F y from mul_lt_of_lt_one_left hp hb)))).mono
        fun _ h => le_of_lt h
  filter_upwards [ae_all_iff.mpr (fun y : F.range => he y)] with ω hω
  have hh := eventually_all.mpr hω
  exact hh.mono fun _ h y hy => h ⟨y,hy⟩

def portion (F : Grid) (p : Gas n) (β : ℝ) (i : Fin n) (y : Particle) : ℝ :=
  β * flag F y (label p i) + (mass μ F y - β * count F p y)

def coefficient (F : Grid) (p : Gas n) (β : ℝ) (i : Fin n) (y : Particle) : ℝ :=
  portion μ F p β i y / mass μ F y

omit [IsProbabilityMeasure μ] in
lemma portion_ge (hp : Fits μ F p β) (i : Fin n) {y : Particle} (hy : y ∈ F.range) :
    β * flag F y (label p i) ≤ portion μ F p β i y :=
  le_add_of_nonneg_right (sub_nonneg.mpr (hp y hy))

omit [IsProbabilityMeasure μ] in
lemma portion_nn (hp : Fits μ F p β) (hb : 0 ≤ β) (i : Fin n) {y : Particle}
    (hy : y ∈ F.range) : 0 ≤ portion μ F p β i y :=
  (mul_nonneg hb (flag_nn _ _ _)).trans (portion_ge μ hp i hy)

omit [IsProbabilityMeasure μ] in
lemma coef_nn (hp : Fits μ F p β) (hb : 0 ≤ β) (i : Fin n) {y : Particle}
    (hy : y ∈ F.range) : 0 ≤ coefficient μ F p β i y :=
  div_nonneg (portion_nn μ hp hb i hy) (mass_nn μ _ _)

lemma portion_sum [NeZero n] (F : Grid) (p : Gas n) (β : ℝ) (i : Fin n) :
    ∑ y ∈ F.range, portion μ F p β i y = 1 := by
  simp only [portion,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    flag_sum,mass_sum,count_sum]
  ring

omit [IsProbabilityMeasure μ] in
lemma portion_total [NeZero n] (F : Grid) (p : Gas n) (β : ℝ) (y : Particle) :
    ∑ i, portion μ F p β i y = n * mass μ F y := by
  have he : n*count F p y = ∑ i, flag F y (label p i) := avg_spec _
  simp only [portion,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  rw [←he]; ring

omit [IsProbabilityMeasure μ] in
lemma coef_eq [NeZero n] (hp : Fits μ F p β) (hb : 0 ≤ β) (i : Fin n) {y : Particle}
    (hy : y ∈ F.range) :
    coefficient μ F p β i y * mass μ F y = portion μ F p β i y := by
  by_cases h : mass μ F y = 0
  · have hh : portion μ F p β i y ≤ n * mass μ F y := by
      rw [←portion_total μ F p β]
      exact Finset.single_le_sum (fun j _ => portion_nn μ hp hb j hy) (Finset.mem_univ _)
    rw [h,mul_zero] at hh ⊢
    exact le_antisymm (portion_nn μ hp hb i hy) hh
  exact div_mul_cancel₀ _ h

def segment (F : Grid) (p : Gas n) (β : ℝ) (i : Fin n) (y : Particle) :=
  ENNReal.ofReal (coefficient μ F p β i y) • μ.restrict (cell F y)

def mixture (F : Grid) (p : Gas n) (β : ℝ) (i : Fin n) :=
  ∑ y ∈ F.range, segment μ F p β i y

lemma segment_cell [NeZero n] (hp : Fits μ F p β) (hb : 0 ≤ β) (i : Fin n) {y : Particle}
    (hy : y ∈ F.range) {S : Set Particle} (hs : cell F y ⊆ S) :
    segment μ F p β i y S = ENNReal.ofReal (portion μ F p β i y) := by
  have he : μ (cell F y) = ENNReal.ofReal (mass μ F y) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [segment,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' (cell_meas _ _),
    inter_eq_right.mpr hs,he,←ENNReal.ofReal_mul (coef_nn μ hp hb i hy),coef_eq μ hp hb i hy]

lemma mixture_prob [NeZero n] (hp : Fits μ F p β) (hb : 0 ≤ β) (i : Fin n) :
    IsProbabilityMeasure (mixture μ F p β i) := by
  rw [isProbabilityMeasure_iff,mixture,Measure.finsetSum_apply]
  have h := Finset.sum_congr (s₁ := F.range) rfl (fun y hy =>
    segment_cell μ hp hb i hy (subset_univ _))
  rw [h,←ENNReal.ofReal_sum_of_nonneg (fun _ hy => portion_nn μ hp hb i hy),
    portion_sum,ENNReal.ofReal_one]

lemma mixture_sum [NeZero n] (hp : Fits μ F p β) (hb : 0 ≤ β) :
    ∑ i, mixture μ F p β i = (n:ℝ≥0∞) • μ := by
  have h (y : Particle) (hy : y ∈ F.range) :
      ∑ i, segment μ F p β i y = (n:ℝ≥0∞) • μ.restrict (cell F y) := by
    by_cases hz : mass μ F y = 0
    · have h0 := Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff
        (measure_ne_top μ (cell F y))).mp hz)
      simp [segment,h0]
    simp only [segment,←Finset.sum_smul]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => coef_nn μ hp hb i hy)]
    simp only [coefficient,←Finset.sum_div,portion_total,mul_div_cancel_right₀ _ hz,
      ENNReal.ofReal_natCast]
  unfold mixture
  rw [Finset.sum_comm,Finset.sum_congr rfl h,←Finset.smul_sum,cell_split]

def allocate [NeZero n] (hp : Fits μ F p β) (hb : 0 ≤ β) : Transport n μ where
  row := mixture μ F p β
  prob := mixture_prob μ hp hb
  total := mixture_sum μ hp hb


end Gases.RingGas.Maxwell.Approximation
