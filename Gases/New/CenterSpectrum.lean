module

public import Gases.Models

public import Gases.New.CenterLaw

@[expose] public section
/-! Spectral obstructions on the physical energy surface. We identify the
entire point spectrum of the center factor. For the full flow this proves
inclusion, and gives a nonconstant first integral on every resonant shell. -/
noncomputable section
namespace Gases.CenterTheory
open Set Real Surface MeasureTheory Filter Dynamics Micro UnitAddTorus
open General (U)
open scoped ENNReal

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def freq (P : Momentum) (n : Mode) := 2 * dot n P

theorem phase_add (u v t : ℝ) : phase (u+v) t = phase u t * phase v t := by
  simp only [phase,add_mul,Complex.ofReal_add,Complex.exp_add]

theorem phase_inverse (u t : ℝ) : phase (-u) t * phase u t = 1 := by
  rw [←phase_add,neg_add_cancel,phase_zero]

theorem translation_preserves (P : Momentum) : Preserves haar (translation P) :=
  fun s => measurePreserving_add_left haar (drift P s + drift P s)

theorem character_translation (P : Momentum) (n : Mode) (s : ℝ) (x : Center) :
    mFourier n (translation P s x) = phase (freq P n) s * mFourier n x := by
  have E : mFourier n (drift P s) = phase (dot n P) s := by
    simpa [dot,neg_mul,add_comm] using! character_drift (-n) P s
  rw [translation,character_add,character_add,E,freq,two_mul,phase_add]

/-- Every nonzero mode has zero average, including at a resonant momentum. -/
theorem character_mean {n : Mode} (hn : n ≠ 0) : ∫ x, mFourier n x ∂haar = 0 := by
  obtain ⟨P,hP⟩ := (Line.mk n hn 0).proper
  change dot n P ≠ 0 at hP
  obtain ⟨t,ht⟩ := opposite (u:=0) (v:=freq P n) (mul_ne_zero two_ne_zero hP).symm
  have E : (∫ x, mFourier n (translation P t x) ∂haar) = ∫ x, mFourier n x ∂haar :=
    integral_add_left_eq_self (mFourier n) _
  simp_rw [character_translation,ht,phase_zero,neg_one_mul] at E
  rw [integral_neg] at E
  exact neg_eq_self.mp E

lemma character_nonconstant {n : Mode} (hn : n ≠ 0) (z : ℂ) :
    ¬∀ᵐ x ∂haar, mFourier n x = z := by
  intro h
  have hz : z = 0 := by
    have H := integral_congr_ae (show (fun x => mFourier n x) =ᵐ[haar] fun _ => z from h)
    simpa [character_mean hn,eq_comm] using! H
  obtain ⟨x,hx⟩ := h.exists
  have M := character_abs n x
  rw [hx,hz,norm_zero] at M
  exact zero_ne_one M

/-- An eigenfunction of a translation has no Fourier coefficient off the
frequency level. No common exceptional set of points for all times is used. -/
lemma coefficient_vanish {P : Momentum} {u : ℝ} {f : Center → ℂ}
    (H : ∀ t, ∀ᵐ x ∂haar, f (translation P t x) = phase u t * f x)
    {n : Mode} (hne : u ≠ freq P n) : mFourierCoeff f n = 0 := by
  obtain ⟨t,ht⟩ := opposite (u:=u) (v:=freq P n) hne
  have hh : phase (freq P (-n)) t * phase u t = -1 := by
    have E : freq P (-n) = -(freq P n) := by simp [freq,dot]; ring
    rw [E]
    have K := phase_inverse (freq P n) t
    rw [ht] at K
    rw [mul_neg] at K
    exact neg_eq_iff_eq_neg.mp K
  have E : (∫ x, mFourier (-n) (translation P t x) * f (translation P t x) ∂haar) =
      mFourierCoeff f n :=
    integral_add_left_eq_self (fun x => mFourier (-n) x * f x) _
  have J : mFourierCoeff f n = -(mFourierCoeff f n) := by
    refine E.symm.trans ?_
    unfold mFourierCoeff
    rw [←integral_neg]
    apply integral_congr_ae
    filter_upwards [H t] with x hx
    rw [hx,character_translation,smul_eq_mul,mul_mul_mul_comm,hh,neg_one_mul]
  exact neg_eq_self.mp J.symm

lemma unimodular_frequency {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {S : ℝ → X → X} (hp : Preserves μ S)
    {u : ℝ} {f : X → ℂ} (hm : Measurable f) (hn : ∀ x, ‖f x‖ = 1)
    (H : ∀ s x, f (S s x) = phase u s * f x) :
    u ∈ frequencies μ S := by
  by_contra he
  obtain ⟨x,hx⟩ := (no_eigenfunction hp he hm (fun x => (hn x).le)
    (fun s => Eventually.of_forall (H s))).exists
  have J := hn x
  rw [hx,norm_zero] at J
  exact zero_ne_one J

/-- The factor on the sum of the positions has exactly the frequencies
2 k · P. This includes the zero mode. -/
theorem translation_spectrum (P : Momentum) :
    frequencies haar (translation P) = range (freq P) := by
  ext u
  constructor
  · rintro ⟨f,hf,H⟩
    by_contra hu
    apply hf
    apply (hasSum_mFourier_series_L2 f).unique
    have he : (fun n : Mode => mFourierCoeff f n • mFourierLp 2 n) =
        (fun _ : Mode => (0 : Lp ℂ 2 haar)) := by
      funext n
      rw [coefficient_vanish H (fun he => hu ⟨n,he.symm⟩),zero_smul]
      rfl
    erw [he]
    exact hasSum_zero
  · rintro ⟨n,rfl⟩
    exact unimodular_frequency (translation_preserves P) (mFourier n).continuous.measurable
      (character_abs n) (character_translation P n)

theorem translation_ergodic_iff (P : Momentum) :
    SetErgodic haar (translation P) ↔ Irrational P := by
  constructor
  · intro h n hn he
    have H (s : ℝ) : ∀ᵐ x ∂haar, mFourier n (translation P s x) = mFourier n x :=
      Eventually.of_forall fun x => by rw [character_translation,freq,he,mul_zero,phase_zero,one_mul]
    obtain ⟨z,hz⟩ := h.functions _ (mFourier n).continuous.measurable
      (fun x => (character_abs n x).le) H
    exact character_nonconstant hn z hz
  · intro h
    apply ergodic_of_invariants (translation_preserves P)
    intro f hm hb hi
    refine ⟨_,constant_of_modes f hm hb ?_⟩
    intro n hn
    apply coefficient_vanish (P:=P) (u:=0)
    · simpa using! hi
    · exact (mul_ne_zero two_ne_zero (h n hn)).symm

variable {F : ℝ → ℝ → ℝ} {P : Momentum} {S : ℝ → Shell F P → Shell F P}

/-- The function exp(2 i n · (q₁ + q₂)) on the physical square. -/
def observable (n : Mode) (z : Shell F P) := mFourier n (sumPos z)

lemma observable_meas (n : Mode) : Measurable (observable (F:=F) (P:=P) n) :=
  (mFourier n).continuous.measurable.comp sumPos_meas

lemma observable_norm (n : Mode) (z : Shell F P) : ‖observable n z‖ = 1 :=
  character_abs _ _

theorem observable_nonconstant (h : Smooth₂ (U F)) (P : Momentum)
    {n : Mode} (hn : n ≠ 0) (z : ℂ) : ¬∀ᵐ x ∂law F P, observable n x = z := by
  intro H
  apply character_nonconstant hn z
  rw [←(sumPos_law h P).map_eq]
  exact (ae_map_iff sumPos_meas.aemeasurable
    (measurableSet_eq_fun (mFourier n).continuous.measurable measurable_const)).mpr H

theorem Motion.eigen (h : Motion F P S) (n : Mode) (s : ℝ) (x : Shell F P) :
    observable n (S s x) = phase (freq P n) s * observable n x := by
  rw [observable,h.factor,character_translation]
  rfl

theorem Motion.center_spectrum (h : Motion F P S) :
    range (freq P) ⊆ frequencies (law F P) S := by
  haveI := probability h.properties.smooth P
  rintro _ ⟨n,rfl⟩
  exact unimodular_frequency h.preserves (observable_meas n) (observable_norm n) (h.eigen n)

theorem Motion.first_integral (h : Motion F P S) {n : Mode} (hn : n ≠ 0)
    (he : dot n P = 0) :
    (∀ s x, observable n (S s x) = observable n x) ∧
     ∀ z, ¬∀ᵐ x ∂law F P, observable n x = z := by
  refine ⟨fun s x => ?_,observable_nonconstant h.properties.smooth P hn⟩
  rw [h.eigen,freq,he,mul_zero,phase_zero,one_mul]

theorem Motion.necessary (h : Motion F P S) (he : SetErgodic (law F P) S) :
    Irrational P :=
  (translation_ergodic_iff P).mp
    (quotient_ergodic (sumPos_law h.properties.smooth P)
      (fun t => (translation_preserves P t).measurable)
      (fun t => Eventually.of_forall (h.factor t)) he)

/-- Failure of weak mixing in the self-product definition. This includes
both irrational and resonant values of the total momentum. -/
theorem Motion.not_weak_mixing (h : Motion F P S) :
    ¬SetErgodic ((law F P).prod (law F P)) (fun s => Prod.map (S s) (S s)) := by
  intro H
  haveI := probability h.properties.smooth P
  let n : Mode := fun _ => 1
  let f (z : Shell F P × Shell F P) := mFourier n (sumPos z.1 - sumPos z.2)
  have hm : Measurable f := (mFourier n).continuous.measurable.comp
    ((sumPos_meas.comp measurable_fst).sub (sumPos_meas.comp measurable_snd))
  have hi (s : ℝ) : ∀ᵐ z ∂(law F P).prod (law F P), f (Prod.map (S s) (S s) z) = f z := by
    apply Eventually.of_forall
    intro z
    simp only [f,Prod.map_fst,Prod.map_snd,h.factor,translation,add_sub_add_left_eq_sub]
  obtain ⟨w,hw⟩ := H.functions f hm (fun _ => (character_abs n _).le) hi
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod hw).exists
  have hn : -n ≠ 0 := neg_ne_zero.mpr (fun e => by
    have t := congrFun e 0
    simp [n] at t)
  apply observable_nonconstant h.properties.smooth P hn (w / mFourier n (sumPos x))
  filter_upwards [hx] with y hy
  have hnz : mFourier n (sumPos x) ≠ 0 := norm_ne_zero_iff.mp
    (by rw [character_abs]; exact one_ne_zero)
  rw [eq_div_iff hnz,mul_comm]
  change mFourier n (sumPos x-sumPos y) = w at hy
  rw [sub_eq_add_neg,character_add] at hy
  have eq : mFourier n (-sumPos y) = mFourier (-n) (sumPos y) := by
    simp only [mFourier, ContinuousMap.coe_mk,Pi.neg_apply,fourier_apply,neg_smul,smul_neg]
  rw [eq] at hy
  exact hy

end Gases.CenterTheory
