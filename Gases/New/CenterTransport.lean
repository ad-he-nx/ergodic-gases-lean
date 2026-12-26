module

public import Gases.New.CenterScale

@[expose] public section
/-! Spectra and ergodicity under the physical square scaling. -/
noncomputable section
namespace Gases.CenterTheory
open Set Real MeasureTheory Filter Dynamics Micro
open Surface hiding U
open General (U)
open Mechanics (norm2 Plane)
open scoped ENNReal

section Change
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {S : ℝ → X → X} {T : ℝ → Y → Y}
    {c : ℝ}

theorem factor_frequencies {f : X → Y} (hf : MeasurePreserving f μ ν)
    (hp : Preserves μ S) (link : ∀ t x, f (S t x) = T t (f x)) :
    frequencies ν T ⊆ frequencies μ S := by
  rintro u ⟨g,hg,H⟩
  refine ⟨Lp.compMeasurePreserving _ hf g,?_,?_⟩
  · rw [←norm_ne_zero_iff,Lp.norm_compMeasurePreserving]
    exact norm_ne_zero_iff.mpr hg
  · intro t
    have e := Lp.coeFn_compMeasurePreserving g hf
    filter_upwards [e,(hp t).quasiMeasurePreserving.ae e,
      hf.quasiMeasurePreserving.ae (H t)] with x hx hy hz
    rw [hx,hy,Function.comp_apply,Function.comp_apply,link,hz]

lemma conjugate_preserves {e : X ≃ᵐ Y} (he : MeasurePreserving e μ ν)
    (hp : Preserves μ S) (link : ∀ t x, e (S t x) = T t (e x)) :
    Preserves ν T := by
  have E : T = transport e S := by
    funext t y
    simpa [transport] using! (link t (e.symm y)).symm
  rw [E]
  exact transport_preserves he hp

theorem conjugate_invariance {e : X ≃ᵐ Y} (he : MeasurePreserving e μ ν)
    (hp : Preserves μ S) (link : ∀ t x, e (S t x) = T t (e x)) :
    (SetErgodic ν T ↔ SetErgodic μ S) ∧ frequencies ν T = frequencies μ S := by
  have hq := conjugate_preserves he hp link
  have hr := MeasurePreserving.symm e he
  have back (t : ℝ) (y : Y) : e.symm (T t y) = S t (e.symm y) := by
    apply e.injective
    rw [link,e.apply_symm_apply,e.apply_symm_apply]
  refine ⟨⟨?_,?_⟩,Subset.antisymm (factor_frequencies he hp link) (factor_frequencies hr hq back)⟩
  · exact quotient_ergodic hr (fun t => (hp t).measurable)
      (fun t => Eventually.of_forall (back t))
  · exact quotient_ergodic he (fun t => (hq t).measurable)
      (fun t => Eventually.of_forall (link t))

def faster (S : ℝ → X → X) (c : ℝ) (t : ℝ) := S (c*t)

lemma faster_ergodic (hp : Preserves μ S) (hc : 0 < c) :
    SetErgodic μ (faster S c) ↔ SetErgodic μ S := by
  constructor
  · intro h
    refine ⟨hp,fun B hm hi => h.2 B hm (fun t => hi (c*t))⟩
  · intro h
    refine ⟨fun t => hp (c*t),fun B hm hi => h.2 B hm (fun t => ?_)⟩
    simpa only [faster,mul_div_cancel₀ _ hc.ne'] using! hi (t/c)

theorem faster_frequencies (μ : Measure X) (S : ℝ → X → X) (hc : 0 < c) :
    frequencies μ (faster S c) = (fun u => c*u) '' frequencies μ S := by
  ext u
  constructor
  · rintro ⟨g,hg,H⟩
    refine ⟨u / c,⟨g,hg,fun t => ?_⟩,mul_div_cancel₀ u hc.ne'⟩
    have J := H (t/c)
    rw [show faster S c (t/c) = S t by rw [faster,mul_div_cancel₀ _ hc.ne'],
      show phase u (t/c) = phase (u/c) t by unfold phase; ring_nf] at J
    exact J
  · rintro ⟨v,⟨g,hg,H⟩,rfl⟩
    refine ⟨g,hg,fun t => ?_⟩
    rw [show phase (c*v) t = phase v (c*t) by unfold phase; ring_nf]
    exact H (c*t)

end Change

variable {F : ℝ → ℝ → ℝ} {c : ℝ} {P : Momentum}
    {S : ℝ → Shell F (input P c) → Shell F (input P c)}

def scaleMotion (hc : 0 < c) (S : ℝ → Shell F (input P c) → Shell F (input P c)) :=
  transport (scaleEquiv F hc P) (faster S c)

theorem scaleMotion_link (hc : 0 < c) (S : ℝ → Shell F (input P c) → Shell F (input P c))
    (t : ℝ) (z : Shell F (input P c)) :
    scaleEquiv F hc P (S (c*t) z) = scaleMotion hc S t (scaleEquiv F hc P z) :=
  (transport_link (scaleEquiv F hc P) (faster S c) t z).symm

theorem scale_motion (h : Motion F (input P c) S) (hc : 0 < c) :
    Motion (scaled F c) P (scaleMotion hc S) := by
  let e := scaleEquiv F hc P
  refine ⟨scaled_properties h.properties hc,⟨?_,?_⟩,?_,
    transport_preserves (scale_law h.properties hc P) (fun t => h.preserves (c*t)),?_⟩
  · intro y
    simp [scaleMotion,transport,faster,h.action.1]
  · intro s t y
    simp [scaleMotion,transport,faster,h.action.2,mul_add]
  · exact e.measurable.comp (h.jointly.comp ((measurable_fst.const_mul c).prodMk
      (e.symm.measurable.comp measurable_snd)))
  · intro y
    obtain ⟨p,q,H⟩ := h.particles (e.symm y)
    refine ⟨scalePath p c,scalePath q c,fun s => ⟨scale_particles hc (fun t => (H t).1) s,?_⟩⟩
    rw [scale_view,(H (c*s)).2]
    rfl

theorem scale_ergodicity (h : Motion F (input P c) S) (hc : 0 < c) :
    SetErgodic (law (scaled F c) P) (scaleMotion hc S) ↔
      SetErgodic (law F (input P c)) S := by
  have E : Preserves (law F (input P c)) (faster S c) := fun t => h.preserves (c*t)
  exact (conjugate_invariance (scale_law h.properties hc P) E
    (scaleMotion_link hc S)).1.trans (faster_ergodic h.preserves hc)

/-- The scaled flow at momentum P has the full spectrum of the unscaled
flow at momentum P/c multiplied by c, including any noncentral modes. -/
theorem scale_spectrum (h : Motion F (input P c) S) (hc : 0 < c) :
    frequencies (law (scaled F c) P) (scaleMotion hc S) =
      (fun u => c*u) '' frequencies (law F (input P c)) S := by
  have E : Preserves (law F (input P c)) (faster S c) := fun t => h.preserves (c*t)
  exact (conjugate_invariance (scale_law h.properties hc P) E
    (scaleMotion_link hc S)).2.trans (faster_frequencies _ S hc)

/-- The disintegration statement is for every energy and momentum, before
the normalized probability is taken on the distinguished joint level. -/
theorem Motion.disintegration {T : ℝ → Shell F P → Shell F P} (h : Motion F P T)
    {g : Plane × ℝ × ((Center × Center) × Pair) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a, g (total a.2,pairEnergy (General.squareB F) a,a) ∂squareBase.prod volume) =
      ∫⁻ Q, ∫⁻ E, ∫⁻ a, g (Q,E,a) ∂pairShell squareBase (General.squareB F) Q E :=
  disintegrate_pair_joint (U_desc_meas h.properties.smooth).neg hg

end Gases.CenterTheory
