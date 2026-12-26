module

public import Gases.Models

public import Gases.New.CenterSpectrum

@[expose] public section
/-! Scale velocities by c and time by c. To prescribe the *new* total
momentum P, the input shell has total momentum P/c. The coordinate
identification preserves the normalized Liouville measures, with no
appeal to abstract uniqueness of disintegration on a single level. -/
noncomputable section
namespace Gases.CenterTheory
open Set Real MeasureTheory Filter Dynamics Micro
open Surface hiding U
open Mechanics (norm2 Plane polar polar_sq rH half)
open General (U)
open Cap (Path)
open scoped ENNReal

variable {F : ℝ → ℝ → ℝ} {c : ℝ} {P : Momentum}

theorem scaled_U (F : ℝ → ℝ → ℝ) (hc : 0 < c) :
    U (scaled F c) = fun x y => c^2 * U F x y := by
  funext x y
  simp only [U, General.A, scaled, mul_add, exp_add, two_mul (log c), exp_log hc]
  ring

theorem scaled_B (F : ℝ → ℝ → ℝ) (hc : 0 < c) (q : Center × Center) :
    General.squareB (scaled F c) q = c^2 * General.squareB F q := by
  simp only [General.squareB,scaled_U F hc,U_desc,mul_neg]

private lemma scaled_axis {f : ℝ → ℝ} (h : axisZero f) (c : ℝ) :
    axisZero (fun x => c^2 * f x) := by
  simp only [axisZero,deriv_const_mul_field,h.1,h.2.1,h.2.2,mul_zero,and_self]

theorem scaled_properties (h : SquareProperties (U F)) (hc : 0 < c) :
    SquareProperties (U (scaled F c)) := by
  rw [scaled_U F hc]
  refine ⟨contDiff_const.mul h.smooth,fun x y => congrArg _ (h.even x y),
    fun x y => congrArg _ (h.periodic₁ x y),fun x y => congrArg _ (h.periodic₂ x y),
    ?_,?_,fun y => scaled_axis (h.zeros₁ y) c,fun x => scaled_axis (h.zeros₂ x) c⟩
  · intro x y h₁ h₂ h₃
    rw [deriv_const_mul_field,mul_left_comm]
    exact mul_pos (sq_pos_of_pos hc) (h.force₁ _ _ h₁ h₂ h₃)
  · intro x y h₁ h₂ h₃
    rw [deriv_const_mul_field,mul_left_comm]
    exact mul_pos (sq_pos_of_pos hc) (h.force₂ _ _ h₁ h₂ h₃)

theorem scaled_analytic (h : Approx.Analytic₂ (U F)) (hc : 0 < c) :
    Approx.Analytic₂ (U (scaled F c)) := by
  rw [scaled_U F hc]
  exact fun z => analyticAt_const.mul (h z)

def input (P : Momentum) (c : ℝ) : Momentum := fun i => P i / c

lemma momentum_scale (P : Momentum) (hc : 0 < c) :
    c • cartesian (input P c) = cartesian P := by
  ext <;> simp only [cartesian,input,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp

def stretch (c : ℝ) (z : SquarePhase) : SquarePhase :=
  (z.1,c • z.2)

lemma norm2_scale (p : Plane) (c : ℝ) : norm2 (c • p) = c^2 * norm2 p := by
  simp only [norm2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma stretch_mem (F : ℝ → ℝ → ℝ) (hc : 0 < c) (P : Momentum) (z : SquarePhase) :
    stretch c z ∈ squareShell (U (scaled F c)) (cartesian P) ↔
      z ∈ squareShell (U F) (cartesian (input P c)) := by
  have E : U_desc (U (scaled F c)) z.1 = c^2 * U_desc (U F) z.1 := by
    rw [scaled_U F hc]; rfl
  simp only [squareShell,mem_setOf_eq,stretch,Prod.smul_fst,Prod.smul_snd,←smul_add,E,
    ←momentum_scale P hc,norm2_scale]
  refine and_congr ?_ ?_
  · exact (smul_right_injective _ hc.ne').eq_iff
  · rw [←mul_add, mul_div_assoc, ←mul_add, mul_div_assoc]
    exact (mul_right_injective₀ (sq_pos_of_pos hc).ne').eq_iff

lemma stretch_inverse (hc : 0 < c) (z : SquarePhase) :
    stretch c (stretch c⁻¹ z) = z := by
  simp [stretch,smul_inv_smul₀ hc.ne']

lemma stretch_meas (c : ℝ) : Measurable (stretch c) :=
  measurable_fst.prodMk (measurable_snd.const_smul c)

def scaleEquiv (F : ℝ → ℝ → ℝ) (hc : 0 < c) (P : Momentum) :
    Shell F (input P c) ≃ᵐ Shell (scaled F c) P where
  toFun z := ⟨stretch c z.1,(stretch_mem F hc P z.1).mpr z.2⟩
  invFun z := ⟨stretch c⁻¹ z.1,(stretch_mem F hc P _).mp (by rw [stretch_inverse hc]; exact z.2)⟩
  left_inv z := Subtype.ext (by simp [stretch,inv_smul_smul₀ hc.ne'])
  right_inv z := Subtype.ext (stretch_inverse hc z.1)
  measurable_toFun := ((stretch_meas c).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := ((stretch_meas c⁻¹).comp measurable_subtype_coe).subtype_mk

theorem scale_pairPoint (F : ℝ → ℝ → ℝ) (hc : 0 < c) (P : Momentum) (z : ParamSpace) :
    scaleEquiv F hc P (pairPoint F (input P c) z) = pairPoint (scaled F c) P z := by
  apply Subtype.ext
  change stretch c (pairParam (cartesian (input P c)) (General.squareB F) z) =
    pairParam (cartesian P) (General.squareB (scaled F c)) z
  have e : √(General.squareB (scaled F c) z.1) = c * √(General.squareB F z.1) := by
    rw [scaled_B F hc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]
  rw [←momentum_scale P hc]
  simp only [stretch,pairParam,assemble,combine,param,rH,zero_add,div_one,e,polar,half,
    Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,Prod.mk_add_mk,Prod.mk_sub_mk,smul_eq_mul]
  ext <;> simp <;> ring

/-- The probability is unchanged in the position and angle coordinates. -/
theorem scale_law (h : SquareProperties (U F)) (hc : 0 < c) (P : Momentum) :
    MeasurePreserving (scaleEquiv F hc P) (law F (input P c)) (law (scaled F c) P) := by
  have H := pairPoint_law h.smooth (input P c)
  have K := pairPoint_law (scaled_properties h hc).smooth P
  refine ⟨(scaleEquiv F hc P).measurable,?_⟩
  rw [←H.map_eq,Measure.map_map (scaleEquiv F hc P).measurable H.measurable,
    show scaleEquiv F hc P ∘ pairPoint F (input P c) = pairPoint (scaled F c) P from
      funext (scale_pairPoint F hc P),K.map_eq]

def scalePath (p : Path) (c : ℝ) : Path where
  x t := p.x (c*t)
  y t := p.y (c*t)
  u t := c * p.u (c*t)
  v t := c * p.v (c*t)

lemma scale_view (p q : Path) (c t : ℝ) :
    particleView (scalePath p c) (scalePath q c) t = stretch c (particleView p q (c*t)) := rfl

lemma scale_particles {p q : Path} (hc : 0 < c)
    (H : ∀ s, PairMotion (U F) (cartesian (input P c)) p q s) (s : ℝ) :
    PairMotion (U (scaled F c)) (cartesian P) (scalePath p c) (scalePath q c) s := by
  have dc : HasDerivAt (fun t => c*t) c s := by simpa using! (hasDerivAt_id' s).const_mul c
  have J := H (c*s)
  rw [scaled_U F hc]
  constructor
  · simpa only [Function.comp_def,scalePath,mul_comm] using! J.px.comp s dc
  · simpa only [Function.comp_def,scalePath,mul_comm] using! J.py.comp s dc
  · simpa only [Function.comp_def,scalePath,mul_comm] using! J.qx.comp s dc
  · simpa only [Function.comp_def,scalePath,mul_comm] using! J.qy.comp s dc
  · convert! (J.pu.comp s dc).const_mul c using 1
    simp only [scalePath,gradX,deriv_const_mul_field]
    ring
  · convert! (J.pv.comp s dc).const_mul c using 1
    simp only [scalePath,gradY,deriv_const_mul_field]
    ring
  · convert! (J.qu.comp s dc).const_mul c using 1
    simp only [scalePath,gradX,deriv_const_mul_field]
    ring
  · convert! (J.qv.comp s dc).const_mul c using 1
    simp only [scalePath,gradY,deriv_const_mul_field]
    ring
  · rw [←momentum_scale P hc,←J.momentum]
    simp only [scalePath,Prod.smul_mk,smul_eq_mul,mul_add]
  · rw [←momentum_scale P hc,norm2_scale]
    have E := J.energy
    simp only [scalePath,Cap.Path.w] at E ⊢
    linear_combination c^2 * E

end Gases.CenterTheory
