module

public import Gases.NullProjection
public import Gases.FiberJoint
public import Gases.FiberSplitting

@[expose] public section
/-! A transverse arc swept for positive time has positive projected
two-dimensional measure if its parameter set has positive length. Neither
the arc parameter subset nor the target set needs to be measurable. -/
noncomputable section
namespace Gases.Surface
open ODE Real MeasureTheory Set Function Filter NullProjection

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
    {γ : ℝ → State} {s : ℝ} {v : State}

def arcSweep (Φ : ℝ → State → State) (γ : ℝ → State) (p : Plane) :=
  Φ p.2 (γ p.1)

lemma sweep_rank (g : GeometricConclusions F Φ) (hd : HasDerivAt γ v s) (hv : v ≠ 0)
    (ht : contact F (γ s) v = 0) (t : ℝ) :
    DifferentiableAt ℝ (arcSweep Φ γ) (s,t) ∧
    Injective (fderiv ℝ (arcSweep Φ γ) (s,t)) := by
  let p := (s,t)
  let f := arcSweep Φ γ
  have H : DifferentiableAt ℝ f p :=
    (g.flow.joint_diff g.field_smooth.continuous _).comp p
      (differentiableAt_snd.prodMk (hd.differentiableAt.comp p differentiableAt_fst))
  let M := fderiv ℝ f p
  have H₁ : M (1,0) = fderiv ℝ (Φ t) (γ s) v := by
    have a : HasDerivAt (fun r => Φ t (γ r)) (M (1,0)) s :=
      H.hasFDerivAt.comp_hasDerivAt (l := f) (l' := M) (f := fun x => (x,t)) s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
    exact a.unique ((g.flow.diff t (γ s)).hasFDerivAt.comp_hasDerivAt s hd)
  have H₂ : M (0,1) = fderiv ℝ (Φ t) (γ s) (vector F unitRate (γ s)) := by
    have b : HasDerivAt (fun r => Φ r (γ s)) (M (0,1)) t :=
      H.hasFDerivAt.comp_hasDerivAt (l := f) (l' := M) (f := fun x => (s,x)) t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
    rw [transport_vector g]
    exact b.unique (g.flow.motion (γ s) t)
  refine ⟨H,?_⟩
  intro x y he
  let z := x-y
  have E : M z = 0 := by
    change M x = M y at he
    rw [show z = x-y from rfl,map_sub,he,sub_self]
  rw [columns M z,H₁,H₂,← map_smul,← map_smul,← map_add] at E
  have E' := g.flow.undo (γ s) (z.1 • v + z.2 • vector F unitRate (γ s)) t
  rw [E,map_zero] at E'
  have K := congrArg (contactLin F (γ s)) E'
  rw [map_zero,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at K
  change (0:ℝ) = z.1 * contact F (γ s) v + z.2 * contact F (γ s)
    (vector F unitRate (γ s)) at K
  rw [ht,g.normal,mul_zero,zero_add,mul_one] at K
  rw [← K,zero_smul,add_zero] at E'
  exact sub_eq_zero.mp (show z = 0 from Prod.ext
    ((smul_eq_zero.mp E'.symm).resolve_right hv) K.symm)

lemma DropsNull.mono {A B : Set State} (h : DropsNull A) (hs : B ⊆ A) : DropsNull B :=
  ⟨measure_mono_null (image_mono hs) h.1,measure_mono_null (image_mono hs) h.2.1,
    measure_mono_null (image_mono hs) h.2.2⟩

theorem arc_null (g : GeometricConclusions F Φ) {A : Set State} {γ : ℝ → State} {D : Set ℝ}
    (h : ∀ s ∈ D, ∃ v, HasDerivAt γ v s ∧ v ≠ 0 ∧ contact F (γ s) v = 0 ∧
      ∃ r : ℝ, 0 < r ∧ ∀ t, |t| ≤ r → Φ t (γ s) ∈ A)
    (ha : DropsNull A) : volume D = 0 := by
  let S := {z : Plane | z.1 ∈ D ∧ arcSweep Φ γ z ∈ A}
  have rank (z : Plane) (hz : z ∈ S) :
      DifferentiableAt ℝ (arcSweep Φ γ) z ∧ Injective (fderiv ℝ (arcSweep Φ γ) z) := by
    obtain ⟨v,hd,hv,ht,_⟩ := h z.1 hz.1
    exact sweep_rank g hd hv ht z.2
  have H := null_domain (fun z hz => (rank z hz).1) (fun z hz => (rank z hz).2)
    (ha.mono (by rintro _ ⟨z,hz,rfl⟩; exact hz.2))
  rw [Measure.volume_eq_prod] at H
  rw [measure_eq_zero_iff_ae_notMem] at H ⊢
  filter_upwards [Measure.ae_ae_of_ae_prod H] with s hs
  intro hd
  obtain ⟨_,_,_,_,r,hr,hq⟩ := h s hd
  have hn : volume (Icc (-r) r) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hs] with t ht using fun hst => ht ⟨hd,hq t (abs_le.mpr hst)⟩
  rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at hn
  linarith

end Gases.Surface
