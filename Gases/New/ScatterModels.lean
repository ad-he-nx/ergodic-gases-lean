module

public import Gases.New.ScatterSolution
public import Gases.New.ScatterProfile

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 155000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

variable [NeZero n] [IsProbabilityMeasure μ] (P : Transport n μ)

omit [NeZero n] [IsProbabilityMeasure μ] in
lemma variable_index {Y : Type} [TopologicalSpace Y] {f : ℝ → Fin n → Y}
    (hf : Continuous f) : Continuous fun z : ℝ × Ticket n => f z.1 z.2.1 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc : Continuous fun z : ℝ × Ticket n => z.2.1 := continuous_fst.comp continuous_snd
  have he : ∀ᶠ u in 𝓝 z, u.2.1 = z.2.1 :=
    (hc.continuousAt (x := z)).eventually (p := fun i => i = z.2.1) (by simp [nhds_discrete])
  apply (((continuous_apply z.2.1).comp (hf.comp continuous_fst)).continuousAt).congr
  exact he.mono (by intro u hu; simp only [Function.comp_apply,hu])

omit [IsProbabilityMeasure μ] in
lemma pc (hk : Small κ) (p : Gas n) : Continuous fun t => physical hk t p :=
  (physical_action (n := n) hk).2.2.comp (f := fun t : ℝ => (t,p)) (by fun_prop)

def finite (hk : Small κ) (p : Gas n) : Solution (joint P) κ where
  x t z := (physical hk t p).1 z.1
  v t z := (physical hk t p).2 z.1
  lift t z := (flow hk t (sectionMap p)).1 z.1
  cx := variable_index (f := fun t => (physical hk t p).1) (pc hk p).fst
  cv := variable_index (f := fun t => (physical hk t p).2) (pc hk p).snd
  coe t z := rfl
  dx t z := (trajectory hk (sectionMap p)).x t z.1
  dv t z := by
    let x := (flow hk t (sectionMap p)).1
    change HasDerivAt _ (∫ y, kern κ ((x z.1 : Angle) - (x y.1 : Angle)) ∂joint P) t
    rw [joint_fst P (fun i => kern κ ((x z.1:Angle)-(x i:Angle)))]
    simp_rw [←AddCircle.coe_sub,kern_eq,avg,div_eq_inv_mul]
    exact (trajectory hk (sectionMap p)).v t z.1
  major T := by
    have hc : Continuous fun t => (physical hk t p).2 :=
      (pc hk p).snd
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
      (hc.norm.continuousOn (s := Icc (-T) T))
    refine ⟨_,integrable_const C,fun t ht z => ?_⟩
    exact (norm_le_pi_norm ((physical hk t p).2) z.1).trans
      (hC (mem_image_of_mem _ (abs_le.mp ht)))

namespace Data

def continuum (h : Data κ ε) (Q : Transport n (freeLaw ε 0)) : Solution (joint Q) κ where
  x t z := X h.d t z.2
  v t z := h.V t z.2
  lift t z := h.L t z.2
  cx := (X_cont h.d).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  cv := h.V_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  coe t z := h.lift_eq t z.2
  dx t z := h.L_deriv z.2 t
  dv t z := by
    have hc : Continuous fun y => kern κ (X h.d t z.2 - X h.d t y) :=
      (kern_cont κ).comp (continuous_const.sub (X_space h.d t))
    rw [←integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable,(joint_snd Q).map_eq]
    exact h.V_deriv z.2 t
  major T := by
    haveI := freeLaw_prob h.unit 0
    have hi := (joint_snd Q).integrable_comp_of_integrable (freeLaw_moment h.unit 0)
    refine ⟨_,hi.add (integrable_const (exp T * (κ*ε))),fun t ht z => ?_⟩
    apply (h.V_size _ _).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by linarith [(abs_le.mp ht).1])) (mul_nonneg h.small.1.le h.pos.le))
end Data
end Gases.RingGas.Scattering

