module

public import Gases.New.WindingChange

@[expose] public section
/-! The modulated Maxwellian pushed through a periodic smooth scattering
correction has a strictly positive smooth density in physical position
and velocity. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

namespace Change

def initial (ε : ℝ) (p : Particle) : ℝ := gaussianPDFReal 0 1 p.2 * shifted ε 0 p

theorem initial_law (ε : ℝ) :
    freeLaw ε 0 = (angular.prod volume).withDensity (fun y => ENNReal.ofReal (initial ε y)) := by
  rw [freeLaw,equilibrium,normal,gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity_right (measurable_gaussianPDF _ _),
    ←withDensity_mul _ (show Measurable (fun z : Particle => gaussianPDF 0 1 z.2) from
      (measurable_gaussianPDF _ _).comp measurable_snd)
      (shifted_cont ε 0).measurable.ennreal_ofReal]
  congr 1
  funext p
  exact (ENNReal.ofReal_mul (q:=shifted ε 0 p) (gaussianPDFReal_nonneg 0 1 p.2)).symm

theorem initial_pos {ε : ℝ} (he : |ε| < 1) (p : Particle) : 0 < initial ε p := by
  refine mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) ?_
  have h (x : Angle) : |ε*cosine x| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cosine_le x)).trans_lt he
  unfold shifted density
  linarith [(abs_lt.mp (h (p.1-((0*p.2:ℝ):Angle)))).1]

theorem initial_smooth (ε : ℝ) : ContDiff ℝ ∞ (initial ε ∘ wrap) := by
  simp only [Function.comp_def,initial,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,
    shifted,zero_mul,AddCircle.coe_zero,wrap,density,cosine_coe]
  fun_prop

end Change

theorem smooth_push {ε : ℝ} (he : |ε| < 1) (U : ℝ × ℝ → ℝ × ℝ)
    (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U)
    (p : ∀ x v : ℝ, U (x+2*π,v) = U (x,v)) (Φ : Particle → Particle)
    (eq : ∀ x v : ℝ, Φ ((x:Angle),v) = (((x+(U (x,v)).1:ℝ):Angle),v+(U (x,v)).2)) :
    ∃ f : Particle → ℝ, Continuous f ∧ (∀ y, 0 < f y) ∧
      ContDiff ℝ ∞ (fun z : ℝ × ℝ => f ((z.1:Angle),z.2)) ∧
      (freeLaw ε 0).map Φ = (angular.prod volume).withDensity (fun y => ENNReal.ofReal (f y)) := by
  rw [Change.initial_law]
  have P : Function.Periodic U Change.period := by
    rintro ⟨x,v⟩
    simp [Change.period,Prod.mk_add_mk,p]
  obtain ⟨f,c,h,d,_,m⟩ := Change.smooth_change s l P (Φ:=Φ) (fun z => eq z.1 z.2)
    (Change.initial_smooth ε) (Change.initial_pos he)
  exact ⟨f,c,h,d,m⟩

end Gases.RingGas.Maxwell
