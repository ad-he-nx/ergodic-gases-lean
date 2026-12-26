module

public import Gases.New.RadialPoint
public import Gases.New.RingAmbient

@[expose] public section
/-! Reduction of ambient Liouville volume in a slab to radial integrals
over the zero-momentum fibres. All the integrals here are unnormalized. -/
noncomputable section
namespace Gases.RingGas.Radial
open Set Real Filter Topology MeasureTheory Metric
open scoped ENNReal

variable {n : ℕ} {κ δ : ℝ} {f : Gas n → ℝ}

def slab (κ : ℝ) (n : ℕ) (δ : ℝ) : Set (Gas n) :=
  {p | energy κ (sectionMap p) ∈ Ico ((n:ℝ)/2) ((n:ℝ)/2 + δ)}

def test (f : Gas n → ℝ) (x : Positions n) (v : Hyper n) := f (place (x,v))

lemma test_cont (hf : Continuous f) (x : Positions n) : Continuous (test f x) :=
  (hf.comp place_cont).comp (continuous_const.prodMk continuous_id)

def sectionAverage (κ : ℝ) (f : Gas n → ℝ) (δ : ℝ) (x : Positions n) :=
  average (test f x) (kinetic κ x) δ

def annTest (κ : ℝ) (f : Gas n → ℝ) (δ : ℝ) : Positions n × Hyper n → ℝ :=
  (place ⁻¹' slab κ n δ).indicator (f ∘ place)

variable [NeZero n]

lemma energy_formula (κ : ℝ) (p : Gas n) :
    energy κ (sectionMap p) =
      (n:ℝ)/2 + ((∑ i, p.2 i ^ 2) - kinetic κ p.1)/2 := by
  simp only [energy,sectionMap,kinetic,available,potential_modes]
  ring

lemma slab_meas (κ δ : ℝ) (n : ℕ) [NeZero n] : MeasurableSet (slab κ n δ) := by
  have hc : Continuous (fun p : Gas n => energy κ (sectionMap p)) := by
    simp_rw [energy_formula]
    have hsum : Continuous (fun p : Gas n => ∑ i, p.2 i ^ 2) := by fun_prop
    exact continuous_const.add ((hsum.sub ((kinetic_cont κ).comp continuous_fst)).div_const _)
  exact hc.measurable measurableSet_Ico

lemma place_slab (κ δ : ℝ) (x : Positions n) (v : Hyper n) :
    place (x,v) ∈ slab κ n δ ↔ v ∈ ann n (kinetic κ x) δ := by
  rw [slab,mem_setOf_eq,energy_formula,mem_Ico,mem_ann,← not_lt (a := ‖v‖) (b := √(kinetic κ x)),Real.lt_sqrt (norm_nonneg _),
    Real.lt_sqrt (norm_nonneg _),not_lt]
  simp only [place,← hyper_sq]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

lemma annTest_int (κ δ : ℝ) (f : Gas n → ℝ) (x : Positions n) :
    (∫ v, annTest κ f δ (x,v)) = ∫ v in ann n (kinetic κ x) δ, test f x v := by
  rw [← integral_indicator (ann_meas _ _ _)]
  congr 1
  funext v
  by_cases hv : v ∈ ann n (kinetic κ x) δ
  · have h : (x,v) ∈ place ⁻¹' slab κ n δ := (place_slab _ _ _ _).mpr hv
    rw [annTest,indicator_of_mem h,indicator_of_mem hv]
    rfl
  have h : (x,v) ∉ place ⁻¹' slab κ n δ := mt (place_slab _ _ _ _).mp hv
  rw [annTest,indicator_of_notMem h,indicator_of_notMem hv]

lemma sectionAverage_meas (κ δ : ℝ) (hf : Continuous f) :
    Measurable (sectionAverage κ f δ) := by
  have hm : StronglyMeasurable (annTest κ f δ) :=
    ((hf.comp place_cont).stronglyMeasurable.indicator (place_meas (slab_meas κ δ n)))
  have h := (hm.integral_prod_right' (ν := volume)).measurable.div_const δ
  simp only [annTest_int] at h
  exact h

def cap (κ : ℝ) (n : ℕ) := √((n:ℝ)*(1+κ)+2)

lemma vel_bound (hk : Small κ) (x : Positions n) {v : Hyper n} (hd : δ ≤ 1)
    (hv : v ∈ ann n (kinetic κ x) δ) : v ∈ closedBall 0 (cap κ n) := by
  rw [mem_closedBall,dist_zero_right]
  refine (mem_ann.mp hv).2.le.trans (sqrt_le_sqrt (add_le_add
    (mul_le_mul_of_nonneg_left (available_bound hk (lift x)).2 (by positivity)) ?_))
  linarith

lemma compact_box (κ : ℝ) (n : ℕ) :
    IsCompact ((univ : Set (Positions n)) ×ˢ closedBall (0 : Hyper n) (cap κ n)) :=
  isCompact_univ.prod (isCompact_closedBall _ _)

lemma slab_integrable (hk : Small κ) (hf : Continuous f) (hd : δ ≤ 1) :
    Integrable (annTest κ f δ) ((uniform n).prod volume) := by
  refine IntegrableOn.integrable_indicator ?_ (place_meas (slab_meas κ δ n))
  refine ((hf.comp place_cont).continuousOn.integrableOn_compact (compact_box κ n)).mono_set ?_
  rintro ⟨x,v⟩ h
  exact ⟨trivial,vel_bound hk x hd ((place_slab κ δ x v).mp h)⟩

lemma slab_eq (hk : Small κ) (hf : Continuous f) (hd : δ ≤ 1) :
    (∫ p in slab κ n δ, f p ∂ambient n) / δ =
      ∫ x, sectionAverage κ f δ x ∂uniform n := by
  rw [ambient,setIntegral_map (slab_meas κ δ n) hf.aestronglyMeasurable place_meas.aemeasurable,
    ← integral_indicator (place_meas (slab_meas κ δ n))]
  change (∫ p, annTest κ f δ p ∂(uniform n).prod volume) / δ = _
  rw [integral_prod _ (slab_integrable hk hf hd),← integral_div]
  simp only [annTest_int,sectionAverage,average]

theorem sectionAverage_bound [Nontrivial (Hyper n)] (hk : Small κ) (hf : Continuous f) :
    ∃ C : ℝ, ∀ δ ∈ Ioc (0:ℝ) 1, ∀ x, ‖sectionAverage κ f δ x‖ ≤ C := by
  obtain ⟨B,hB⟩ := (compact_box κ n).exists_bound_of_continuousOn
    (hf.comp place_cont).continuousOn
  obtain ⟨K,_,hK⟩ := dq_bound hk n
  refine ⟨|B| * (K * unitVol n),?_⟩
  intro δ hd x
  have hb (v : Hyper n) (hv : v ∈ ann n (kinetic κ x) δ) : ‖test f x v‖ ≤ |B| :=
    (hB (x,v) ⟨trivial,vel_bound hk x hd.2 hv⟩).trans (le_abs_self _)
  apply (average_bound hd.1 hb).trans
  rw [volume_ann (kinetic_pos hk x) hd.1]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hK x δ hd) (unitVol_pos n).le) (abs_nonneg _)

end Gases.RingGas.Radial
