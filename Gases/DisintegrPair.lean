module

public import Gases.Models

public import Gases.DisintegrShell

@[expose] public section
/-! Disintegration in the two original planar momenta, with both total
momentum and total energy as parameters. The transformation to center
and relative momentum is written as two shears of determinant one. -/
noncomputable section
namespace Gases.Micro
open Real MeasureTheory Set Mechanics Filter
open scoped ENNReal

@[fun_prop] lemma half_cont : Continuous half := by unfold half; fun_prop
@[fun_prop] lemma norm2_cont : Continuous norm2 := by unfold norm2; fun_prop
@[fun_prop] lemma combine_cont : Continuous (Function.uncurry combine) := by
  unfold Function.uncurry combine
  fun_prop

lemma total_combine (Q p : Plane) : total (combine Q p) = Q := by
  ext <;> simp [total,combine,half]

lemma kinetic_combine (Q p : Plane) :
    (norm2 (combine Q p).1 + norm2 (combine Q p).2)/2 = norm2 Q/4 + norm2 p := by
  simp only [combine,half,norm2,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  ring

lemma momentum_shear {f : Pair → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f a) = ∫⁻ Q, ∫⁻ p, f (combine Q p) := by
  haveI : (volume : Measure Plane).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.volume_eq_prod,lintegral_prod _ hf.aemeasurable]
  have h (x : Plane) :
      (∫⁻ y : Plane, f (x,y)) = ∫⁻ Q : Plane, f (x,Q-x) := by
    simpa only [sub_eq_add_neg] using!
      (lintegral_add_right_eq_self (μ := volume) (fun y => f (x,y)) (-x)).symm
  simp_rw [h]
  rw [lintegral_lintegral_swap (f := fun x Q => f (x,Q-x)) (by unfold Function.uncurry; fun_prop)]
  refine lintegral_congr fun Q => ?_
  rw [← lintegral_add_right_eq_self (fun p => f (p,Q-p)) (half Q)]
  have he (p : Plane) : (p+half Q,Q-(p+half Q)) = combine Q p := by
    ext <;> simp [combine,half] <;> ring
  simp_rw [he]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : X → ℝ} {f : X × Pair → ℝ≥0∞}

@[fun_prop] lemma assemble_meas (Q : Plane) : Measurable (assemble (X := X) Q) := by
  unfold assemble combine half
  fun_prop

omit [MeasurableSpace X] in
lemma assembled_energy (B : X → ℝ) (Q : Plane) (a : X × Plane) :
    pairEnergy B (assemble Q a) = norm2 Q/4 + energy 1 B a := by
  rw [pairEnergy,assemble,energy]
  simp only [kinetic_combine,one_mul,add_sub_assoc]

theorem supported_pair (hB : Measurable B) (Q : Plane) (E : ℝ) :
    ∀ᵐ a ∂pairShell μ B Q E, total a.2 = Q ∧ pairEnergy B a = E := by
  unfold pairShell
  apply (ae_map_iff (assemble_meas Q).aemeasurable ?_).mpr
  · filter_upwards [supported zero_lt_one hB (E - norm2 Q/4)] with a ha
    exact ⟨total_combine _ _,by rw [assembled_energy,ha,add_sub_cancel]⟩
  · change MeasurableSet ({x : X × Pair | total x.2 = Q} ∩ {x | pairEnergy B x = E})
    apply MeasurableSet.inter
    · exact measurableSet_eq_fun (by unfold total; fun_prop) measurable_const
    · exact measurableSet_eq_fun (by unfold pairEnergy norm2; fun_prop) measurable_const

instance pairShell_finite [IsFiniteMeasure μ] : IsFiniteMeasure (pairShell μ B Q E) := by
  unfold pairShell
  infer_instance

lemma momentum_shear_prod [SFinite μ] (hf : Measurable f) :
    (∫⁻ a, f a ∂μ.prod volume) = ∫⁻ Q, ∫⁻ a, f (assemble Q a) ∂μ.prod volume := by
  have h : Measurable (fun z : (X × Plane) × Plane =>
      f (z.1.1,combine z.1.2 z.2)) := by
    unfold combine half
    fun_prop
  have hm : Measurable (fun z : X × Plane => ∫⁻ p, f (z.1,combine z.2 p)) :=
    Measurable.lintegral_prod_right h
  rw [lintegral_prod _ hf.aemeasurable]
  calc
    _ = ∫⁻ x, ∫⁻ Q, ∫⁻ p, f (x,combine Q p) ∂volume ∂volume ∂μ := by
      exact lintegral_congr (fun x => momentum_shear (f := fun a => f (x,a))
        (hf.comp (measurable_const.prodMk measurable_id)))
    _ = _ := by
      rw [lintegral_lintegral_swap (f := fun x Q => ∫⁻ p, f (x,combine Q p)) hm.aemeasurable]
      refine lintegral_congr fun Q => ?_
      exact (lintegral_prod (fun a => f (assemble Q a)) (hf.comp (assemble_meas Q)).aemeasurable).symm

theorem disintegrate_pair [SFinite μ] (hB : Measurable B) (hf : Measurable f) :
    (∫⁻ a, f a ∂μ.prod volume) =
      ∫⁻ Q, ∫⁻ E, ∫⁻ a, f a ∂pairShell μ B Q E := by
  rw [momentum_shear_prod hf]
  refine lintegral_congr fun Q => ?_
  rw [disintegrate (f := fun a => f (assemble Q a)) zero_lt_one hB (hf.comp (assemble_meas Q))]
  simp only [pairShell,lintegral_map hf (assemble_meas Q)]
  simpa only [sub_eq_add_neg] using!
    (lintegral_add_right_eq_self (μ := volume)
      (fun E => ∫⁻ a, f (assemble Q a) ∂shell μ 1 B E) (-(norm2 Q/4))).symm

theorem disintegrate_pair_joint [SFinite μ] (hB : Measurable B)
    {g : Plane × ℝ × (X × Pair) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a, g (total a.2,pairEnergy B a,a) ∂μ.prod volume) =
      ∫⁻ Q, ∫⁻ E, ∫⁻ a, g (Q,E,a) ∂pairShell μ B Q E := by
  rw [disintegrate_pair (f := fun a => g (total a.2,pairEnergy B a,a)) hB (by
    unfold total pairEnergy norm2; fun_prop)]
  refine lintegral_congr fun Q => lintegral_congr fun E => lintegral_congr_ae ?_
  filter_upwards [supported_pair hB Q E] with a ha
  simp only [ha.1,ha.2]

end Gases.Micro
