module

public import Gases.Hopf

@[expose] public section
/-! A finite maximal inequality gives positive lower density at almost
every point of a measurable set. No pointwise ergodic theorem is needed. -/
noncomputable section
namespace Gases.Returns
open MeasureTheory Set Real Topology Filter
open scoped ENNReal

variable {X : Type*} 
    {T : X → X} {U : Set X}

def visits (T : X → X) (U : Set X) (x : X) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, U.indicator (1 : X → ℝ) (T^[j] x)

lemma visits_succ (x : X) (n : ℕ) :
    visits T U x (n+1) = visits T U x n + U.indicator 1 (T^[n] x) :=
  Finset.sum_range_succ _ _

def deficit (T : X → X) (U : Set X) (c : ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | n+1, x => max 0 (c - U.indicator (1 : X → ℝ) x + deficit T U c n (T x))

variable {c : ℝ}

lemma def_nonneg (n : ℕ) (x : X) : 0 ≤ deficit T U c n x := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

lemma def_mono (x : X) : Monotone (fun n => deficit T U c n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact def_nonneg _ _
  | succ n ih =>
    simp only [deficit]
    exact max_le_max le_rfl (add_le_add_right (ih (T x)) _)

lemma def_bound (n : ℕ) (x : X) :
    c * n - visits T U x n ≤ deficit T U c n x := by
  induction n generalizing x with
  | zero => simp [visits,deficit]
  | succ n ih =>
    have h : visits T U x (n+1) = visits T U (T x) n + U.indicator 1 x := by
      simp only [visits,Finset.sum_range_succ',Function.iterate_succ_apply,Function.iterate_zero_apply]
    rw [h,deficit]
    push_cast
    exact le_trans (by linarith [ih (T x)]) (le_max_right _ _)

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma def_meas (ht : Measurable T) (hu : MeasurableSet U) (n : ℕ) :
    Measurable (deficit T U c n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_const.max ((measurable_const.sub
      (measurable_const.indicator hu)).add (ih.comp ht))

lemma def_int (ht : MeasurePreserving T μ μ) (hu : MeasurableSet U) (n : ℕ) :
    Integrable (deficit T U c n) μ := by
  induction n with
  | zero => exact integrable_const _
  | succ n ih =>
    have H : Integrable (deficit T U c n) (μ.map T) := ht.map_eq.symm ▸ ih
    exact (integrable_const 0).sup (((integrable_const c).sub
      ((integrable_const 1).indicator hu)).add (H.comp_measurable ht.measurable))

def low (T : X → X) (U : Set X) (c : ℝ) (n : ℕ) :=
  U ∩ {x | 0 < deficit T U c n x}

omit [MeasurableSpace X] in
lemma def_point (hc : 0 < c) (n : ℕ) (x : X) :
    deficit T U c n x - deficit T U c n (T x) ≤ c - (low T U c n).indicator 1 x := by
  by_cases a : 0 < deficit T U c n x
  · have H := def_mono (T := T) (U := U) (c := c) x (Nat.le_succ n)
    change deficit T U c n x ≤ max 0 (c - U.indicator 1 x + deficit T U c n (T x)) at H
    rw [show (low T U c n).indicator (1 : X → ℝ) x = U.indicator 1 x by
      by_cases hx : x ∈ U <;> simp [low,hx,a]]
    exact sub_le_iff_le_add.mpr ((le_max_iff.mp H).resolve_left (not_le.mpr a))
  · rw [indicator_of_notMem (show x ∉ low T U c n from fun h => a h.2)]
    linarith [def_nonneg (T := T) (U := U) (c := c) n (T x)]

theorem maximal (ht : MeasurePreserving T μ μ) (hu : MeasurableSet U)
    (hc : 0 < c) (n : ℕ) : μ.real (low T U c n) ≤ c * μ.real univ := by
  have H := def_int (c := c) ht hu n
  have F : Integrable (deficit T U c n) (μ.map T) := by rwa [ht.map_eq]
  have L : MeasurableSet (low T U c n) := hu.inter (measurableSet_lt measurable_const (def_meas (c := c) ht.measurable hu n))
  have J : Integrable ((low T U c n).indicator (1 : X → ℝ)) μ :=
    (integrable_const 1).indicator L
  have I := integral_mono (H.sub (F.comp_measurable ht.measurable))
    ((integrable_const c).sub J) (def_point hc n)
  simp only [Pi.sub_apply] at I
  rw [integral_sub H (F.comp_measurable ht.measurable),integral_sub (integrable_const c) J] at I
  simp only [Function.comp_apply] at I
  rw [← integral_map ht.measurable.aemeasurable F.aestronglyMeasurable,ht.map_eq,
    integral_const,integral_indicator_one L, smul_eq_mul] at I
  linarith


theorem frequency (ht : MeasurePreserving T μ μ) (hu : MeasurableSet U) :
    ∀ᵐ x ∂μ, x ∈ U → ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, d * n ≤ visits T U x n := by
  let B := {x | ¬ (x ∈ U → ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, d * n ≤ visits T U x n)}
  rw [ae_iff]
  change μ B = 0
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  by_contra! h
  let c := μ.real B / (μ.real univ + 1)
  have hc : 0 < c := div_pos h (by positivity)
  have H : Monotone (low T U c) := by
    intro i j ij x hx
    exact ⟨hx.1,hx.2.trans_le (def_mono _ ij)⟩
  have K : B ⊆ ⋃ n, low T U c n := by
    intro x hx
    by_contra hx'
    apply hx
    intro u
    refine ⟨c,hc,fun n => ?_⟩
    by_contra! a
    exact hx' (mem_iUnion.mpr ⟨n,u,(sub_pos.mpr a).trans_le (def_bound _ _)⟩)
  have L : μ.real (⋃ n, low T U c n) ≤ c * μ.real univ :=
    le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) H)) (Eventually.of_forall (maximal ht hu hc))
  have E : c * (μ.real univ + 1) = μ.real B := div_mul_cancel₀ _ (by positivity)
  linarith [(measureReal_mono (μ := μ) K).trans L]

end Gases.Returns
