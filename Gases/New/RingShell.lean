module

public import Gases.Models

public import Gases.New.RingLaw
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
/-! A concrete probability on phase space. For the velocity direction use
Euclidean volume on the unit ball of the zero-sum subspace, normalized radially.
The radial weighting of the independent angles is (1 - κ D)^((N-3)/2). -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal

variable {n : ℕ} {κ : ℝ}

/- The momentum hyperplane in Euclidean coordinates, with its Euclidean volume. -/

instance disk_probability (n : ℕ) : IsProbabilityMeasure (diskLaw n) := by
  simp only [isProbabilityMeasure_iff,diskLaw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

lemma disk_neighborhood {v : Hyper n} (hv : ‖v‖ < 1) {A : Set (Hyper n)}
    (hA : A ∈ 𝓝 v) : 0 < diskLaw n A := by
  have hvb : v ∈ ball (0:Hyper n) 1 := by simpa [mem_ball] using! hv
  have h : 0 < volume (A ∩ ball (0:Hyper n) 1) :=
    volume.measure_pos_of_mem_nhds (inter_mem hA (isOpen_ball.mem_nhds hvb))
  rw [diskLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' isOpen_ball.measurableSet]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne) h.ne')

lemma avail_lift_cont (κ : ℝ) [NeZero n] :
    Continuous (fun x : Positions n => available κ (lift x)) := by
  have hw : IsOpenMap (wrap (n := n)) :=
    IsOpenMap.piMap (f := fun _ => fun a : ℝ => (a : Angle))
      (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  have he (x : Vec n) : available κ (lift (wrap x)) = available κ x := by
    have hh : potential 1 (lift (wrap x)) = potential 1 x :=
      potential_translate (a := 0) (by intro i; simp)
    rw [potential_modes,potential_modes] at hh
    have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hc : contrast (lift (wrap x)) = contrast x := by
      exact mul_left_cancel₀ h (by linarith)
    rw [available,available,hc]
  apply (hw.isQuotientMap wrap_cont (fun x => ⟨_,wrap_lift x⟩)).continuous_iff.mpr
  simpa only [Function.comp_def,he] using! available_cont (n := n) κ

lemma hyper_coord (i : Fin n) : Continuous (fun a : Hyper n => a.val i) :=
  (PiLp.continuous_apply 2 (fun _ => ℝ) i).comp continuous_subtype_val

variable [NeZero n]

lemma sample_meas (κ : ℝ) : Measurable (sample (n := n) κ) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
  exact ((measurable_const.mul ((avail_lift_cont κ).measurable.comp measurable_fst)).sqrt).mul
    (((hyper_coord i).measurable.comp measurable_snd).div measurable_snd.norm)

lemma sample_cont_at (κ : ℝ) {p : Positions n × Hyper n} (h : p.2 ≠ 0) :
    ContinuousAt (sample κ) p := by
  refine continuousAt_fst.prodMk (continuousAt_pi.mpr fun i => ?_)
  exact ((continuousAt_const.mul ((avail_lift_cont κ).continuousAt.comp continuousAt_fst)).sqrt).mul
    (((hyper_coord i).continuousAt.comp continuousAt_snd).div continuousAt_snd.norm
      (norm_ne_zero_iff.mpr h))

lemma shell_probability (hk : Small κ) (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (shellLaw κ n) := by
  haveI := positions_probability hk n
  unfold shellLaw; infer_instance

theorem shell_marginal (κ : ℝ) :
    (shellLaw κ n).map Prod.fst = positionsLaw κ n := by
  rw [shellLaw,Measure.map_map measurable_fst (sample_meas κ)]
  exact measurePreserving_fst.map_eq

omit [NeZero n] in
lemma hyper_sq (v : Hyper n) : ‖v‖^2 = ∑ i, (v.val i)^2 := by
  rw [Submodule.coe_norm,EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

lemma sample_mem (hk : Small κ) (x : Positions n) {v : Hyper n} (hv : v ≠ 0) :
    sample κ (x,v) ∈ level κ n := by
  apply projectV_mem hk
  · rw [← Finset.sum_div]
    exact (congrArg (· / ‖v‖) (show (∑ i, v.val i) = 0 from v.property)).trans (zero_div _)
  · simp only [div_pow,← Finset.sum_div,← hyper_sq]
    exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))

lemma level_vector (hk : Small κ) {p : Gas n} (hp : p ∈ level κ n) :
    ∃ v : Hyper n, v ≠ 0 ∧ ‖v‖ < 1 ∧ sample κ (p.1,v) = p := by
  let w : Hyper n := ⟨WithLp.toLp 2 p.2,hp.1⟩
  have hw : ‖w‖ ^ 2 = (n:ℝ) * available κ (lift p.1) := by
    rw [hyper_sq]
    exact ((shell_iff _ (lift p.1) p.2).mp hp).2
  have hpos : 0 < (n:ℝ) * available κ (lift p.1) :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (available_pos hk _)
  have hw' : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  let r := (2*‖w‖)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hrw : ‖r • w‖ = 1/2 := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    unfold r
    field_simp
  refine ⟨r • w,norm_pos_iff.mp (by rw [hrw]; norm_num),by rw [hrw]; norm_num,?_⟩
  refine Prod.ext rfl ?_
  funext i
  change √((n:ℝ)*available κ (lift p.1)) * ((r • w : Hyper n).val i / ‖r • w‖) = p.2 i
  rw [← hw,sqrt_sq hw'.le,hrw,Submodule.coe_smul,PiLp.smul_apply,smul_eq_mul]
  change ‖w‖ * (r*p.2 i/(1/2)) = p.2 i
  unfold r
  field_simp

lemma hyper_nontrivial (hk : Small κ) (hn : 2 ≤ n) : Nontrivial (Hyper n) := by
  obtain ⟨v,hv⟩ := accessible hn hk 0
  obtain ⟨w,hw,_⟩ := level_vector hk ((level_cover_iff (0,v)).mpr hv)
  exact ⟨w,0,hw⟩

theorem shell_support (hk : Small κ) (hn : 2 ≤ n) :
    ∀ᵐ p ∂shellLaw κ n, p ∈ level κ n := by
  haveI := positions_probability hk n
  haveI := hyper_nontrivial hk hn
  have hz : ∀ᵐ v ∂diskLaw n, v ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq,not_not,Set.setOf_eq_eq_singleton,diskLaw,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton _)]
    rw [measure_mono_null inter_subset_left (measure_singleton (0 : Hyper n)),mul_zero]
  rw [shellLaw,ae_map_iff (p := fun p => p ∈ level κ n) (sample_meas κ).aemeasurable level_meas]
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hz] with p hp
  exact sample_mem hk p.1 hp

lemma positions_open (hk : Small κ) : (positionsLaw κ n).IsOpenPosMeasure := by
  haveI := positions_probability hk n
  haveI : (uniform n).IsOpenPosMeasure :=
    isOpenPosMeasure_of_addLeftInvariant_of_compact univ isCompact_univ (by simp)
  have hac : uniform n ≪ massPos κ n :=
    withDensity_absolutelyContinuous' (weight_meas κ).aemeasurable
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos (available_pos hk _) _)).ne')
  have hn : (massPos κ n univ)⁻¹ ≠ 0 := by
    intro hn
    have hz : positionsLaw κ n = 0 := by rw [positionsLaw,hn,zero_smul]
    exact NeZero.ne _ hz
  constructor
  intro U hu he
  rw [positionsLaw,Measure.smul_apply,smul_eq_mul]
  exact mul_ne_zero hn (fun h => hu.measure_ne_zero _ he (hac h))

theorem shell_open_pos (hk : Small κ) {U : Set (Gas n)} (hu : IsOpen U)
    (he : (U ∩ level κ n).Nonempty) : 0 < shellLaw κ n U := by
  obtain ⟨p,hp,hs⟩ := he
  obtain ⟨v,hv,hv',e⟩ := level_vector hk hs
  have hmem := (sample_cont_at (p := (p.1,v)) κ hv).preimage_mem_nhds
    (hu.mem_nhds (e.symm ▸ hp))
  rw [nhds_prod_eq,Filter.mem_prod_iff] at hmem
  obtain ⟨A,hA,B,hB,hsub⟩ := hmem
  haveI := positions_open (n := n) hk
  rw [shellLaw,Measure.map_apply (sample_meas κ) hu.measurableSet]
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero ((positionsLaw κ n).measure_pos_of_mem_nhds hA).ne'
    (disk_neighborhood hv' hB).ne')

end Gases.RingGas
