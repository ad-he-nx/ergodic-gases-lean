module

public import Gases.Orbit
public import Gases.Gaps

@[expose] public section
/-! Tempered return times. We use recurrence a second time, on the
sets where the lower frequency constant can be prescribed in advance. -/
noncomputable section
namespace Gases.Returns
open MeasureTheory Set Real Topology Filter Surface

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {T : X → X} {U : Set X}

def block (T : X → X) (U : Set X) (i : ℕ) :=
  U ∩ {x | ∀ n : ℕ, width i * n ≤ visits T U x n}

lemma block_meas (ht : Measurable T) (hu : MeasurableSet U) (i : ℕ) :
    MeasurableSet (block T U i) := by
  apply hu.inter
  rw [setOf_forall]
  refine MeasurableSet.iInter fun n => measurableSet_le measurable_const ?_
  exact Finset.measurable_fun_sum _ fun j _ =>
    (measurable_const.indicator hu).comp (ht.iterate j)

def DenseReturns (S : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∃ j : ℕ, S j ∧ j ≤ n ∧
    (n:ℝ) - j ≤ D + ε * n

theorem repeated (ht : MeasurePreserving T μ μ) (hu : MeasurableSet U) :
    ∀ᵐ x ∂μ, x ∈ U → ∃ i : ℕ, x ∈ block T U i ∧
      DenseReturns (fun j => T^[j] x ∈ block T U i) := by
  have g (i : ℕ) := gaps ht (block_meas ht.measurable hu i)
  filter_upwards [frequency ht hu,ae_all_iff.mpr g] with x f r hx
  obtain ⟨d,hd,h⟩ := f hx
  have L : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi⟩ := (L.eventually (gt_mem_nhds hd)).exists
  have hb : x ∈ block T U i :=
    ⟨hx,fun n => (mul_le_mul_of_nonneg_right hi.le (Nat.cast_nonneg n)).trans (h n)⟩
  refine ⟨i,hb,?_⟩
  intro ε he
  obtain ⟨D,H⟩ := eventually_atTop.1 (r i hb ε he)
  refine ⟨max D 0,le_max_right _ _,fun n => ?_⟩
  rcases le_total D (n : ℝ) with hD|hD
  · obtain ⟨j,hj,hjn,hm⟩ := H n hD
    exact ⟨j,hj,by exact_mod_cast hjn,hm.trans (le_add_of_nonneg_left (le_max_right _ _))⟩
  · exact ⟨0,hb,Nat.zero_le _,by
      simp only [Nat.cast_zero,sub_zero]
      exact hD.trans ((le_max_left D 0).trans (le_add_of_nonneg_right (by positivity)))⟩

end Gases.Returns

namespace Gases.BG
open Set Real Topology Filter
open Returns (DenseReturns)

/-- On each block, visits force a uniform exponential factor from the
beginning of that block. The beginning of a block can be found within a
sublinear distance before any late time. -/
structure Regular (k : ℝ → ℝ) (h c : ℝ) (S : ℕ → Prop) : Prop where
  pos : 0 < h
  small : h ≤ 1
  rate : 0 < c
  start : S 0
  dense : DenseReturns S
  good : ∀ j, S j → ∀ s ∈ Icc (j : ℝ) (j+h), k s ≤ -h
  gains : ∀ j, S j → ∀ (J D : ℝ → ℝ), (∀ s, Field k J D s) →
    ∀ b : ℝ, (j : ℝ)+2 ≤ b → k b ≤ 0 →
    exp (c*(b-j)) * (J j*D j) ≤ J b*D b ∧ exp (-(c*(b-j))) * (J j*D j) ≤ J b*D b

end Gases.BG
