module

public import Gases.Models

public import Gases.New.RingTorus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section
/-! The density in §2 and the zero-mass obstruction. Only the exact position
marginal is needed for the latter, so the velocity direction may be arbitrary. -/
noncomputable section
namespace Gases.RingGas
open Real Set Filter MeasureTheory Dynamics Topology
open scoped ENNReal

instance (n : ℕ) : IsProbabilityMeasure (uniform n) := by unfold uniform; infer_instance
instance (n : ℕ) : (uniform n).IsAddLeftInvariant := by unfold uniform; infer_instance
variable {n : ℕ} {κ : ℝ}

lemma available_cont (κ : ℝ) : Continuous (available (n := n) κ) := by
  unfold available contrast power mode
  fun_prop

lemma weight_meas (κ : ℝ) : Measurable (weight (n := n) κ) :=
  (((available_cont κ).measurable.comp lift_meas).pow measurable_const).ennreal_ofReal

variable [NeZero n]

theorem positions_probability (hk : Small κ) (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (positionsLaw κ n) := by
  let f (z : ℝ) := z ^ (((n:ℝ)-3)/2)
  have hc : ContinuousOn f (Icc (1-κ) (1+κ)) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (by
      change 0 < x
      linarith [hx.1,hk.2])))
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith [hk.1])) hc
  have hb : ∫⁻ x, weight κ x ∂uniform n ≤ ENNReal.ofReal (f y) := by
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (f y))
      (fun x => ENNReal.ofReal_le_ofReal (hy (available_bound hk (lift x))))).trans_eq ?_
    simp
  have hz : (∫⁻ x, weight κ x ∂uniform n) ≠ 0 := by
    intro he
    obtain ⟨x,hx⟩ := ((lintegral_eq_zero_iff (weight_meas κ)).mp he).exists
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
      (available_pos hk (lift x)) (((n:ℝ)-3)/2))).ne' hx
  rw [isProbabilityMeasure_iff,positionsLaw,Measure.smul_apply,smul_eq_mul,
    massPos,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel hz (hb.trans_lt ENNReal.ofReal_lt_top).ne

lemma weight_spin (hk : Small κ) (a : Angle) (x : Positions n) :
    weight κ (spin n a + x) = weight κ x := by
  have he : potential κ (lift (spin n a + x)) = potential κ (lift x) :=
    potential_translate (a := a) (fun i => by rw [wrap_lift,wrap_lift]; rfl)
  rw [potential_modes,potential_modes] at he
  have hp := mul_pos (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ) < n) hk.1
  have hc := mul_left_cancel₀ hp.ne' (show (n:ℝ)*κ * contrast (lift (spin n a+x)) =
      (n:ℝ)*κ * contrast (lift x) by linarith)
  rw [weight,weight,available,available,hc]

theorem positions_invariant (hk : Small κ) (a : Angle) :
    MeasurePreserving (fun x => spin n a + x) (positionsLaw κ n) (positionsLaw κ n) := by
  suffices hh : MeasurePreserving (fun x => spin n a + x) (massPos κ n) (massPos κ n) from
    hh.smul_measure _
  have hm : Measurable (fun x => spin n a + x) := measurable_const.add measurable_id
  refine ⟨hm,Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  rw [lintegral_map hf hm, massPos,lintegral_withDensity_eq_lintegral_mul _ (weight_meas κ)
      (show Measurable (fun x => f (spin n a + x)) from hf.comp hm),lintegral_withDensity_eq_lintegral_mul _ (weight_meas κ) hf]
  have e := lintegral_add_left_eq_self (μ := uniform n) (weight κ * f) (spin n a)
  simp only [Pi.mul_apply,weight_spin hk] at e
  exact e

def total (x : Positions n) := ∑ i, x i
omit [NeZero n] in
lemma total_meas : Measurable (total (n := n)) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

omit [NeZero n] in
lemma shift_total (x : Positions n) (a : Angle) : total (spin n a + x) = n • a + total x := by
  simp [total,spin,Finset.sum_add_distrib]

lemma nth_root (n : ℕ) [NeZero n] (a : Angle) : ∃ b : Angle, n • b = a := by
  obtain ⟨x,rfl⟩ : ∃ x : ℝ, (x : Angle) = a := QuotientAddGroup.mk_surjective a
  refine ⟨↑(x/n),?_⟩
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [mul_div_cancel₀ _ hn]

/-- The equilibrium prediction for the conserved angle is exactly Haar, at every N. -/
theorem total_uniform (hk : Small κ) :
    (positionsLaw κ n).map total = (AddCircle.haarAddCircle : Measure Angle) := by
  haveI := positions_probability hk n
  let μ := (positionsLaw κ n).map total
  let law := (AddCircle.haarAddCircle : Measure Angle)
  haveI hp : IsProbabilityMeasure μ := by unfold μ; infer_instance
  haveI hi : μ.IsAddLeftInvariant := by
    constructor
    intro a
    obtain ⟨b,rfl⟩ := nth_root n a
    have e : (fun x => n • b + x) ∘ (total (n := n)) = total ∘ (spin n b + ·) :=
      funext fun x => (shift_total x b).symm
    unfold μ
    rw [Measure.map_map (show Measurable (fun x : Angle => n • b + x) by fun_prop) total_meas,
      e,← Measure.map_map total_meas (positions_invariant hk b).measurable,
      (positions_invariant hk b).map_eq]
  have he := Measure.isAddLeftInvariant_eq_smul μ law
  let c := μ.addHaarScalarFactor law
  have hc : c = 1 := by
    have ee := congrArg (fun m : Measure Angle => m univ) he
    change μ univ = (c • law) univ at ee
    rw [Measure.smul_apply,measure_univ,measure_univ] at ee
    change (1:ℝ≥0∞) = (c:ℝ≥0∞) * 1 at ee
    rw [mul_one] at ee
    exact_mod_cast ee.symm
  change μ = law
  exact he.trans (by change c • law = law; rw [hc,one_smul])

lemma haar_singleton_null (a : Angle) : (AddCircle.haarAddCircle : Measure Angle) {a} = 0 := by
  haveI : Infinite Angle :=
    (AddCircle.measurableEquivIco (2*π) 0).toEquiv.infinite_iff.mpr
      (Set.Ico.infinite (by linarith [Real.pi_pos]))
  let μ := (AddCircle.haarAddCircle : Measure Angle)
  by_contra h
  exact (measure_ne_top μ univ) (Set.infinite_univ.meas_eq_top
    ⟨μ {a},h,fun x _ => by rw [Measure.addHaar_singleton μ x,Measure.addHaar_singleton μ a]⟩)

theorem angle_uniform (hk : Small κ) {μ : Measure (Gas n)}
    (hm : μ.map Prod.fst = positionsLaw κ n) :
    μ.map J = AddCircle.haarAddCircle := by
  change μ.map (total ∘ Prod.fst) = _
  rw [← Measure.map_map total_meas measurable_fst,hm,total_uniform hk]

theorem null_angle (hk : Small κ) {μ : Measure (Gas n)}
    (hm : μ.map Prod.fst = positionsLaw κ n) (a : Angle) : μ {p | J p = a} = 0 := by
  have he := congrArg (fun m : Measure Angle => m {a}) (angle_uniform hk hm)
  change μ.map J {a} = _ at he
  rw [Measure.map_apply J_cont.measurable (measurableSet_singleton a)] at he
  exact he.trans (haar_singleton_null _)

/-- Every ergodic probability carried on the exact shell is singular to
every measure with the prescribed position marginal. -/
theorem null_components (hk : Small κ) {μ ν : Measure (Gas n)}
    (hm : μ.map Prod.fst = positionsLaw κ n)
    (hs : ∀ᵐ p ∂ν, p ∈ level κ n) (he : SetErgodic ν (physical hk)) :
    ∃ B : Set (Gas n), MeasurableSet B ∧ μ B = 0 ∧ ∀ᵐ p ∂ν, p ∈ B := by
  obtain ⟨a,ha⟩ := ergodic_angle hk hs he
  exact ⟨_,measurableSet_eq_fun J_cont.measurable measurable_const,null_angle hk hm a,ha⟩

theorem not_ergodic (hk : Small κ) {μ : Measure (Gas n)} [IsProbabilityMeasure μ]
    (hm : μ.map Prod.fst = positionsLaw κ n)
    (hs : ∀ᵐ p ∂μ, p ∈ level κ n) : ¬ SetErgodic μ (physical hk) := by
  intro he
  obtain ⟨B,_,hB,h⟩ := null_components hk hm hs he
  exact (h.and (ae_iff.mpr (show μ {p | ¬ (p ∉ B)} = 0 by simpa using! hB))).exists.elim
    (fun p hp => hp.2 hp.1)

end Gases.RingGas
