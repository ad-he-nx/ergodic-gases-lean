module

public import Gases.New.MaxwellLaw

@[expose] public section
/-! A finite angular-velocity mesh for the terminal random sampling.
Its cutoff and diameter allow a W₁ tolerance smaller than N^(-1/4),
including the rescaling onto the kinetic shell. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r : ℝ}

def atlas (r : ℝ) :=
  sectors (r^24) ×ˢ Finset.range (⌊2*r^27⌋₊+1)
abbrev Site (r : ℝ) := ↥(atlas r)
def core (r : ℝ) := {x : Particle | |x.2| ≤ r^3}
def locator (r : ℝ) (x : Particle) : ℕ × ℕ := (⌊arg x.1*r^24⌋₊,⌊(x.2+r^3)*r^24⌋₊)
def region {r : ℝ} (i : Site r) := core r ∩ {x | locator r x = i.val}

lemma core_meas (r : ℝ) : MeasurableSet (core r) :=
  measurableSet_le (continuous_snd.abs.measurable) measurable_const
lemma locator_meas (r : ℝ) : Measurable (locator r) := by
  have hm : Measurable arg :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable
  have hf : Measurable (Nat.floor : ℝ → ℕ) :=
    (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h => Nat.floor_mono h).measurable
  exact (hf.comp ((hm.comp measurable_fst).mul_const _)).prodMk
    (hf.comp ((measurable_snd.add_const _).mul_const _))

lemma region_meas (i : Site r) : MeasurableSet (region i) :=
  (core_meas _).inter ((locator_meas _) (measurableSet_singleton i.val))

lemma sites_card (hr : 10 ≤ r) : (Fintype.card (Site r):ℝ) ≤ 27*r^51 := by
  have hh : 0 < r := by linarith
  have hu : 10 ≤ r^24 := by linarith [pow_le_pow_left₀ (by norm_num) hr 24]
  have hv : (⌊2*r^27⌋₊:ℝ)+1 ≤ 3*r^27 := by
    linarith [Nat.floor_le (show 0 ≤ 2*r^27 by positivity),
      pow_le_pow_left₀ (by norm_num) hr 27]
  unfold Site
  rw [Fintype.card_coe,atlas,Finset.card_product,Finset.card_range,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul (sectors_card hu) hv (by positivity) (by positivity)).trans_eq
  ring

lemma locator_in (hr : 10 ≤ r) {x : Particle} (hx : x ∈ core r) :
    locator r x ∈ atlas r := by
  have hh : 0 < r := by linarith
  simp only [atlas,sectors,locator,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff]
  constructor <;> apply Nat.floor_mono
  · exact mul_le_mul_of_nonneg_right (by linarith [(arg_prop x.1).2,Real.pi_lt_four])
      (by positivity)
  have he : x.2 ≤ r^3 := (abs_le.mp hx).2
  linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ r^24)]

lemma region_disjoint : Pairwise (fun i j : Site r => Disjoint (region i) (region j)) :=
  fun _ _ h => disjoint_left.2 fun _ hx hy => h (Subtype.ext (hx.2.symm.trans hy.2))

lemma covers (hr : 10 ≤ r) : (⋃ i : Site r, region i) = core r := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨_,h⟩ => h.1,fun hx => ⟨⟨locator r x,locator_in hr hx⟩,hx,rfl⟩⟩

lemma region_sum {f : Particle → ℝ} {μ : Measure Particle} (hi : Integrable f μ)
    (hr : 10 ≤ r) :
    ∑ i : Site r, ∫ x in region i, f x ∂μ = ∫ x in core r, f x ∂μ := by
  rw [← integral_biUnion_finset Finset.univ (s := region) (fun _ _ => region_meas _)
    (fun _ _ _ _ h => region_disjoint h) (fun _ _ => hi.restrict)]
  simp [covers hr]

lemma region_close (hr : 10 ≤ r) (i : Site r) {x y : Particle}
    (hx : x ∈ region i) (hy : y ∈ region i) :
    dist x.1 y.1 ≤ 1/r^24 ∧ |x.2-y.2| ≤ 1/r^24 := by
  have hh : 0 < r := by linarith
  have hp : 10 ≤ r^24 := by linarith [pow_le_pow_left₀ (by norm_num) hr 24]
  have hv (z : Particle) (hz : z ∈ region i) :
      (i.val.2:ℝ) ≤ (z.2+r^3)*r^24 ∧ (z.2+r^3)*r^24 < (i.val.2:ℝ)+1 := by
    have hu : 0 ≤ (z.2+r^3)*r^24 :=
      mul_nonneg (by linarith [(abs_le.mp (show |z.2| ≤ r^3 from hz.1)).1]) (by positivity)
    rw [← hz.2]
    exact ⟨Nat.floor_le hu,Nat.lt_floor_add_one _⟩
  refine ⟨?_,?_⟩
  · have hm (z : Particle) (hz : z ∈ region i) : z.1 ∈ panel (r^24) i.val.1 :=
      congrArg Prod.fst hz.2
    simpa only [arg_coe] using! panel_near hp (hm y hy) (panel_restrict hp (hm x hx))
  · rw [le_div_iff₀ (by positivity),← abs_of_pos (show 0 < r^24 by positivity),← abs_mul,abs_le]
    constructor <;> linarith [(hv x hx).1,(hv x hx).2,(hv y hy).1,(hv y hy).2]

end Gases.RingGas.Maxwell
