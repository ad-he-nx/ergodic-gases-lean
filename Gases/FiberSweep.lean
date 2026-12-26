module

public import Gases.Models

public import Gases.FiberJoint
public import Gases.FiberInterval

@[expose] public section
/-! Initial conditions whose trajectory ever hits a corner, or ever
touches a wall with vanishing normal momentum, form a null set. The
time sweep of each affine line of bad states is the differentiable
image of a plane in the three-dimensional unfolded phase space. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter Dynamics

variable {f : State → State} {Φ : ℝ → State → State}

lemma line_sweep_null (g : TangentFlow f Φ) (hf : Continuous f)
    {line : ℝ → State} (hl : Differentiable ℝ line) :
    ∀ᵐ p ∂spaceVol, ∀ t u, Φ t p ≠ line u := by
  let ψ := fun z : State => Φ z.1.1 (line z.1.2)
  have hψ : Differentiable ℝ (fun z : State => (z.1.1,line z.1.2)) := by fun_prop
  have d : Differentiable ℝ ψ := (g.joint_diff hf).comp hψ
  let B : Set State := univ ×ˢ {(0:ℝ)}
  have hB : spaceVol B = 0 := by simp [spaceVol,B,Measure.prod_prod]
  rw [ae_iff]
  apply measure_mono_null _
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero spaceVol d.differentiableOn hB)
  intro p h
  by_contra hn
  apply h
  intro t u e
  apply hn
  exact ⟨((-t,u),0),⟨trivial,rfl⟩,by simp [ψ,←e,g.action,g.start]⟩

def goodLift (p : State) : Prop :=
  (sin p.1.1 = 0 → sin p.1.2 ≠ 0 ∧ cos p.2 ≠ 0) ∧ (sin p.1.2 = 0 → sin p.2 ≠ 0)

lemma goodLift_ae (g : TangentFlow f Φ) (hf : Continuous f) :
    ∀ᵐ p ∂spaceVol, ∀ t, goodLift (Φ t p) := by
  have corner : ∀ᵐ p ∂spaceVol, ∀ n m : ℤ, ∀ t u, Φ t p ≠ ((n*π,m*π),u) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun m =>
      line_sweep_null g hf (line := fun u => ((n*π,m*π),u)) (by fun_prop)
  have tangentX : ∀ᵐ p ∂spaceVol, ∀ n k : ℤ, ∀ t u, Φ t p ≠ ((n*π,u),(2*k+1)*π/2) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k =>
      line_sweep_null g hf (line := fun u => ((n*π,u),(2*k+1)*π/2)) (by fun_prop)
  have tangentY : ∀ᵐ p ∂spaceVol, ∀ m k : ℤ, ∀ t u, Φ t p ≠ ((u,m*π),k*π) :=
    ae_all_iff.mpr fun m => ae_all_iff.mpr fun k =>
      line_sweep_null g hf (line := fun u => ((u,m*π),k*π)) (by fun_prop)
  filter_upwards [corner,tangentX,tangentY] with p hc hx hy t
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp h
    constructor
    · intro a
      obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp a
      exact hc n m t _ (Prod.ext (Prod.ext hn.symm hm.symm) rfl)
    · intro a
      obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp a
      exact hx n k t _ (Prod.ext (Prod.ext hn.symm rfl) hk)
  · intro h a
    obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp h
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp a
    exact hy m k t _ (Prod.ext (Prod.ext rfl hm.symm) hk.symm)

lemma badLift_closed : IsClosed {p : State | ¬goodLift p} := by
  have x : IsClosed {p : State | sin p.1.1 = 0} := isClosed_eq (by fun_prop) continuous_const
  have y : IsClosed {p : State | sin p.1.2 = 0} := isClosed_eq (by fun_prop) continuous_const
  have c : IsClosed {p : State | cos p.2 = 0} := isClosed_eq (by fun_prop) continuous_const
  have s : IsClosed {p : State | sin p.2 = 0} := isClosed_eq (by fun_prop) continuous_const
  convert! (x.inter (y.union c)).union (y.inter s) using 1
  ext p
  simp only [goodLift,mem_setOf_eq,mem_inter_iff,mem_union,ne_eq]
  tauto

lemma goodLift_meas (g : CompleteFlow f Φ) :
    MeasurableSet {p | ∀ t, goodLift (Φ t p)} := by
  let B := {p : State | ¬goodLift p}
  have c : IsSigmaCompact ((univ : Set ℝ) ×ˢ B) :=
    isSigmaCompact_univ.of_isClosed_subset (isClosed_univ.prod badLift_closed) (subset_univ _)
  obtain ⟨K,hK,he⟩ := c.image g.joint
  have eq : {p | ∀ t, goodLift (Φ t p)} = (⋃ n, K n)ᶜ := by
    rw [he]
    ext p
    constructor
    · rintro h ⟨⟨t,q⟩,⟨_,hq⟩,rfl⟩
      exact hq (by simpa only [g.action,neg_add_cancel,g.start] using! h (-t))
    · intro h t
      by_contra ht
      exact h ⟨(-t,Φ t p),⟨trivial,ht⟩,by simp [g.action,g.start]⟩
  rw [eq]
  exact (MeasurableSet.iUnion fun n => (hK n).measurableSet).compl

lemma atWall_fold (x : ℝ) : atWall (wallFold x) ↔ sin x = 0 := by
  constructor
  · intro h
    have e : sin (wallFold x) = 0 := by rcases h with h|h <;> simp [h]
    have hc : cos (wallFold x) = cos x := cos_arccos (neg_one_le_cos x) (cos_le_one x)
    have h₀ := sin_sq_add_cos_sq (wallFold x)
    rw [e,hc] at h₀
    nlinarith [sin_sq_add_cos_sq x]
  · intro h
    have he : cos x = 1 ∨ cos x = -1 := by
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith [sin_sq_add_cos_sq x] : cos x^2 = (1:ℝ)^2)
    rcases he with e|e <;> simp [atWall,wallFold,e]

lemma wallVel_zero (x u : ℝ) : wallVel x u = 0 ↔ u = 0 := by
  unfold wallVel
  split
  · rfl
  · split
    · exact neg_eq_zero
    · rename_i h k
      have hc : cos x ≠ 0 := by
        have := (not_lt.mp h).antisymm (not_lt.mp k)
        intro c
        nlinarith [sin_sq_add_cos_sq x]
      simp [hc]

lemma regularWallState_iff (F : ℝ → ℝ → ℝ) (p : State) :
    regularWallState (wallPhysical F p) ↔ goodLift p := by
  have a : amplitude wallK (asMap F p.1) ≠ 0 := (div_pos (exp_pos _) wall_pos).ne'
  simp only [regularWallState,wallPhysical,atWall_fold,wallVel_zero,goodLift,
    momentum,Mechanics.polar,ne_eq,mul_eq_zero,a,false_or]

variable {P : ℝ → ℝ → ℝ} {e t : ℝ}

lemma wall_move (d : Data P t e) (g : Mech (metricLog P t e) wallK Φ) (p : State) (s : ℝ) :
    wallProject d ((reflection_respects d g).flow s (wallClass p)) =
      wallPhysical (metricLog P t e) (Φ s p) := by
  rw [wallClass,Respects.flow_mk,proj_flow (deck_vector d _) g,wallProject_mk]

/-- Almost every physical orbit avoids both simultaneous reflections and
grazing contacts for all positive and negative times. -/
theorem regular_wall_ae (d : Data P t e) (g : Mech (metricLog P t e) wallK Φ) :
    ∀ᵐ x ∂intervalMeasure, ∀ s, regularWallState
      (wallProject d ((reflection_respects d g).flow s x)) := by
  let A : IntervalSpace → Prop :=
    fun x => ∀ s, regularWallState (wallProject d ((reflection_respects d g).flow s x))
  have lift (p : State) : A (wallClass p) ↔ ∀ s, goodLift (Φ s p) := by
    simp only [A,wall_move d g,regularWallState_iff]
  have hA : MeasurableSet {y | A (identify ReflectRel y)} := by
    have e : {y | A (identify ReflectRel y)} =
        (takeState (N := 1)) ⁻¹' {p | ∀ s, goodLift (Φ s p)} := by
      ext y
      exact (show A (identify ReflectRel y) ↔ ∀ s, goodLift (Φ s (takeState y)) by
        rw [← lift,wallClass,takeState_proj])
    rw [e]
    exact takeState_meas (goodLift_meas g)
  have m : MeasurableSet {x | A x} := hA
  have smooth := vector_smooth (log_smooth d) (physical_smooth wallK)
  have T := tangent_flow (deck_vector d _) smooth g
  apply (ae_map_iff (identify_meas ReflectRel).aemeasurable m).mpr
  apply Measure.ae_smul_measure
  apply (ae_map_iff (proj_cont 1).measurable.aemeasurable hA).mpr
  exact ae_restrict_of_ae ((goodLift_ae T smooth.continuous).mono (fun p h => (lift p).mpr h))

end Gases.Surface
