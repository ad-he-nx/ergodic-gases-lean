module

public import Gases.New.MaxwellResponse

@[expose] public section
/-! Quadrature in the angular variable. Selecting the conditional mean
of the cosine in each sector preserves its moment exactly. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r a : ℝ} {i : ℕ}

def density (a : ℝ) (x : Angle) := 1+a*cosine x
lemma density_cont (a : ℝ) : Continuous (density a) :=
  continuous_const.add (continuous_const.mul cosine_cont)
lemma density_pos (ha : |a| ≤ 1) (x : Angle) : 0 ≤ density a x := by
  have H := mul_le_of_le_one_left (abs_nonneg (cosine x)) ha
  rw [← abs_mul] at H
  unfold density
  linarith [(abs_le.mp (H.trans (cosine_le x))).1]
lemma density_i (a : ℝ) : Integrable (density a) angular := ang_i (density_cont a)
lemma density_total (a : ℝ) : ∫ x, density a x ∂angular = 1 := by
  unfold density
  rw [integral_add (integrable_const _) ((ang_i cosine_cont).const_mul a),
    integral_const_mul,cosine_zero]
  simp
lemma density_moment (a : ℝ) : ∫ x, density a x * cosine x ∂angular = a/2 := by
  simp only [density,add_mul,one_mul,mul_assoc,← sq]
  rw [integral_add (ang_i cosine_cont) ((show Integrable (fun x => cosine x ^ 2) angular from ang_i (cosine_cont.pow 2)).const_mul a),
    integral_const_mul,cosine_zero,cosine_sq]
  ring

def sectors (r : ℝ) := Finset.range (⌊8*r⌋₊+1)
def arg (x : Angle) : ℝ := ((AddCircle.measurableEquivIco (2*π) 0 x).1)
def panel (r : ℝ) (i : ℕ) := {x : Angle | ⌊arg x*r⌋₊ = i}
def confines (r : ℝ) (i : ℕ) := Icc ((i:ℝ)/r) (((i:ℝ)+1)/r)
def share (r a : ℝ) (i : ℕ) := ∫ x in panel r i, density a x ∂angular
lemma mass_pos (ha : |a| ≤ 1) (r : ℝ) (i : ℕ) : 0 ≤ share r a i :=
  integral_nonneg (density_pos ha)
lemma panel_m (r : ℝ) (i : ℕ) : MeasurableSet (panel r i) := by
  have h : Measurable arg :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable
  have hm : Monotone (Nat.floor : ℝ → ℕ) := fun _ _ he => Nat.floor_mono he
  exact (hm.measurable.comp (h.mul_const r)) (measurableSet_singleton i)
lemma arg_coe (x : Angle) : (arg x : Angle) = x :=
  (AddCircle.measurableEquivIco (2*π) 0).symm_apply_apply x
lemma arg_prop (x : Angle) : 0 ≤ arg x ∧ arg x < 2*π := by
  have h : arg x ∈ Ico 0 (0+2*π) := (AddCircle.measurableEquivIco (2*π) 0 x).property
  simpa only [zero_add,mem_Ico] using! h

lemma panel_restrict (hr : 10 ≤ r) {x : Angle} (hx : x ∈ panel r i) :
    arg x ∈ confines r i := by
  have hh : 0 < r := by linarith
  change ⌊arg x * r⌋₊ = i at hx
  subst i
  exact ⟨(div_le_iff₀ hh).mpr (Nat.floor_le (mul_nonneg (arg_prop _).1 hh.le)),
    (le_div_iff₀ hh).mpr (Nat.lt_floor_add_one _).le⟩

lemma panel_near (hr : 10 ≤ r) {x : Angle} {y : ℝ} (hx : x ∈ panel r i)
    (hy : y ∈ confines r i) : dist (y:Angle) x ≤ 1/r := by
  have hu := panel_restrict hr hx
  rw [← arg_coe x,dist_eq_norm,← AddCircle.coe_sub]
  apply (short _).trans
  rw [abs_le]
  have h : ((i:ℝ)+1)/r = (i:ℝ)/r + 1/r := add_div _ _ _
  constructor <;> linarith [hu.1,hu.2,hy.1,hy.2]

lemma panel_sum (hr : 10 ≤ r) {f : Angle → ℝ} (hi : Integrable f angular) :
    ∑ i ∈ sectors r, ∫ x in panel r i, f x ∂angular = ∫ x, f x ∂angular := by
  have he : (⋃ i ∈ sectors r, panel r i) = univ := by
    refine eq_univ_iff_forall.mpr fun x => mem_iUnion₂.mpr ⟨⌊arg x*r⌋₊,?_,rfl⟩
    rw [sectors,Finset.mem_range,Nat.lt_succ_iff]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right
      (by linarith [(arg_prop x).2,Real.pi_lt_four]) (by linarith))
  rw [← integral_biUnion_finset (sectors r) (s := panel r) (fun _ _ => panel_m _ _) ?_
    (fun _ _ => hi.restrict),he,setIntegral_univ]
  exact fun _ _ _ _ hn => disjoint_left.2 fun _ hx hy => hn (Eq.trans (Eq.symm hx) hy)

lemma sector_moment (hr : 10 ≤ r) (ha : |a| ≤ 1) (i : ℕ) :
    ∃ y ∈ confines r i, share r a i * cos y =
      ∫ x in panel r i, density a x * cosine x ∂angular := by
  have hh : 0 < r := by linarith
  have hne : (confines r i).Nonempty := nonempty_Icc.mpr
    (div_le_div_of_nonneg_right (by linarith) hh.le)
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMinOn hne continuous_cos.continuousOn
  obtain ⟨v,hv,hv'⟩ := isCompact_Icc.exists_isMaxOn hne continuous_cos.continuousOn
  have hf (x : Angle) : cos (arg x) = cosine x := by rw [← cosine_coe,arg_coe]
  have hi : Integrable (fun x => density a x * cosine x) angular :=
    ang_i ((density_cont a).mul cosine_cont)
  have he : (∫ x in panel r i, density a x * cosine x ∂angular) ∈
      Icc (share r a i * cos u) (share r a i * cos v) := by
    unfold share
    rw [← integral_mul_const,← integral_mul_const]
    constructor
    · refine setIntegral_mono_on ((density_i a).mul_const _).restrict hi.restrict (panel_m _ _) ?_
      intro x hx
      exact mul_le_mul_of_nonneg_left ((hu' (panel_restrict hr hx)).trans_eq (hf x))
        (density_pos ha x)
    · refine setIntegral_mono_on hi.restrict ((density_i a).mul_const _).restrict (panel_m _ _) ?_
      intro x hx
      exact mul_le_mul_of_nonneg_left ((hf x).symm.trans_le (hv' (panel_restrict hr hx)))
        (density_pos ha x)
  exact isPreconnected_Icc.intermediate_value hu hv
    (continuous_const.mul continuous_cos).continuousOn he

end Gases.RingGas.Maxwell
