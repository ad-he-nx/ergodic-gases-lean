module

public import Gases.Models

public import Gases.New.RingQuantified
public import Gases.New.RingFinal

@[expose] public section
/-! Disintegration of the explicit shell probability over the total angle.
The correcting translation uses the representative in [-π,π), divided by N. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}

lemma rotateGas_cont :
    Continuous (fun z : Angle × Gas n => rotateGas z.1 z.2) := by
  unfold rotateGas spin
  fun_prop

lemma rotateGas_level (a : Angle) (p : Gas n) :
    rotateGas a p ∈ level κ n ↔ p ∈ level κ n := by
  have he : potential κ (lift (spin n a + p.1)) = potential κ (lift p.1) :=
    potential_translate (a := a) (fun i => by rw [wrap_lift,wrap_lift]; rfl)
  simp only [rotateGas,level,mem_preimage,shell,mem_setOf_eq,sectionMap,momentum,energy,he]

lemma rotateGas_field (r : ℝ) :
    Function.Periodic (field (n := n) κ) ((fun _ => r),0) := by
  intro p
  refine Prod.ext (by simp [field]) ?_
  funext i
  simp only [field,Prod.fst_add,acc,Pi.add_apply,add_sub_add_right_eq_sub]

variable [NeZero n]

theorem physical_rotate (hk : Small κ) (a : Angle) (s : ℝ) (p : Gas n) :
    physical hk s (rotateGas a p) = rotateGas a (physical hk s p) := by
  obtain ⟨r,rfl⟩ : ∃ r : ℝ, (r : Angle) = a := QuotientAddGroup.mk_surjective a
  obtain ⟨q,rfl⟩ := cover_onto p
  have he (z : State n) : rotateGas (r : Angle) (cover z) = cover (z + ((fun _ => r),0)) := by
    rw [add_comm,cover_add]
    simp [cover,rotateGas]
    rfl
  rw [he,physical_cover,physical_cover,(flow_complete hk).period (rotateGas_field r),he]

theorem rotate_invariant (hk : Small κ) (a : Angle) :
    MeasurePreserving (rotateGas a) (shellLaw κ n) (shellLaw κ n) := by
  haveI := positions_probability hk n
  let rot := Prod.map (spin n a + ·) (id : Hyper n → Hyper n)
  have he : (rotateGas a) ∘ (sample (n := n) κ) = sample κ ∘ rot := by
    funext p
    have hh : potential 1 (lift (spin n a + p.1)) = potential 1 (lift p.1) :=
      potential_translate (a := a) (fun i => by rw [wrap_lift,wrap_lift]; rfl)
    rw [potential_modes,potential_modes] at hh
    have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hc : contrast (lift (spin n a + p.1)) = contrast (lift p.1) :=
      mul_left_cancel₀ h (by linarith)
    simp only [Function.comp_apply,rotateGas,rot,Prod.map,id_eq,sample]
    refine Prod.ext rfl ?_
    funext i
    simp only [projectV,available,hc]
  have hr : Measurable (rotateGas (n := n) a) :=
    rotateGas_cont.measurable.comp (measurable_const.prodMk measurable_id)
  have hm := positions_invariant (n := n) hk a
  have hm' : Measurable rot := hm.measurable.prodMap measurable_id
  refine ⟨hr,?_⟩
  rw [shellLaw,Measure.map_map hr (sample_meas κ),he,
    ←Measure.map_map (sample_meas κ) hm']
  unfold rot
  rw [←Measure.map_prod_map _ _ hm.measurable measurable_id,hm.map_eq,Measure.map_id]

omit [NeZero n] in
lemma angleRoot_meas (n : ℕ) : Measurable (angleRoot n) :=
  (show Continuous (fun t : ℝ => (t : Angle)) from QuotientAddGroup.continuous_mk).measurable.comp
    ((measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable).div_const _)

lemma root_mul (a : Angle) : n • angleRoot n a = a := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [angleRoot,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ hn]
  exact (AddCircle.measurableEquivIco (2*π) (-π)).symm_apply_apply _

omit [NeZero n] in
lemma tune_joint : Measurable (fun z : Angle × Gas n => tune z.1 z.2) :=
  rotateGas_cont.measurable.comp (((angleRoot_meas n).comp
    (measurable_fst.sub (J_cont.measurable.comp measurable_snd))).prodMk measurable_snd)

omit [NeZero n] in
lemma tune_meas (γ : Angle) : Measurable (tune (n := n) γ) :=
  Measurable.of_uncurry_left (f := tune (n := n)) tune_joint

lemma tune_J (γ : Angle) (p : Gas n) : J (tune γ p) = γ := by
  change total (spin n _ + p.1) = γ
  rw [shift_total,root_mul]
  change γ-J p + J p = γ
  exact sub_add_cancel _ _

theorem conditioned_prob (hk : Small κ) (γ : Angle) :
    IsProbabilityMeasure (conditioned κ n γ) := by
  haveI := shell_probability hk n
  unfold conditioned; infer_instance

theorem conditioned_support (hk : Small κ) (hn : 2 ≤ n) (γ : Angle) :
    ∀ᵐ p ∂conditioned κ n γ, p ∈ level κ n ∧ J p = γ := by
  rw [conditioned,ae_map_iff (p := fun p : Gas n => p ∈ level κ n ∧ J p = γ) (tune_meas γ).aemeasurable
    (level_meas.inter (measurableSet_eq_fun J_cont.measurable measurable_const))]
  filter_upwards [shell_support hk hn] with p hp
  exact ⟨(rotateGas_level _ _).mpr hp,tune_J γ p⟩

theorem conditioned_invariant (hk : Small κ) (hn : 2 ≤ n) (γ : Angle) :
    Dynamics.Preserves (conditioned κ n γ) (physical hk) := by
  have hi := shell_invariant hk hn
  intro t
  refine ⟨(hi t).measurable,?_⟩
  have he : physical hk t ∘ tune γ =ᵐ[shellLaw κ n] tune γ ∘ physical hk t := by
    filter_upwards [shell_support hk hn] with p hp
    simp only [Function.comp_apply,tune,conserved_angle hk hp,physical_rotate]
  rw [conditioned,Measure.map_map (hi t).measurable (tune_meas γ),Measure.map_congr he,
    ← Measure.map_map (tune_meas γ) (hi t).measurable,(hi t).map_eq]

theorem angle_disintegration (hk : Small κ) {f : Gas n → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun γ => ∫⁻ p, f p ∂conditioned κ n γ) ∧
    (∫⁻ γ, ∫⁻ p, f p ∂conditioned κ n γ ∂AddCircle.haarAddCircle) =
      ∫⁻ p, f p ∂shellLaw κ n := by
  haveI := shell_probability hk n
  have hm : Measurable (Function.uncurry (fun γ p => f (tune γ p))) := hf.comp tune_joint
  have hm' : Measurable (Function.uncurry (fun (p : Gas n) (a : Angle) =>
      f (rotateGas (angleRoot n a) p))) :=
    hf.comp (rotateGas_cont.measurable.comp
      (((angleRoot_meas n).comp measurable_snd).prodMk measurable_fst))
  simp_rw [conditioned,lintegral_map hf (tune_meas _)]
  refine ⟨hm.lintegral_prod_right,?_⟩
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hs (p : Gas n) : (∫⁻ γ, f (tune γ p) ∂AddCircle.haarAddCircle) =
      ∫⁻ a : Angle, f (rotateGas (angleRoot n a) p) ∂AddCircle.haarAddCircle := by
    simp only [tune,sub_eq_add_neg]
    exact lintegral_add_right_eq_self (fun a => f (rotateGas (angleRoot n a) p)) (-J p)
  simp_rw [hs]
  rw [lintegral_lintegral_swap hm'.aemeasurable]
  have he (a : Angle) : (∫⁻ p, f (rotateGas (angleRoot n a) p) ∂shellLaw κ n) =
      ∫⁻ p, f p ∂shellLaw κ n := by
    have h := rotate_invariant (n := n) hk (angleRoot n a)
    rw [←lintegral_map hf h.measurable,h.map_eq]
  simp [he]

end Gases.RingGas
