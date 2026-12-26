module

public import Gases.Lift
public import Gases.Saturation
public import Gases.Mechanics

@[expose] public section
/-! Lifted solutions and their mechanical momenta. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE
open Cap (Path)
open scoped ContDiff

abbrev Trajectory := ℝ → State
def ray (F : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (γ : Trajectory) : Path where
  x t := (γ t).1.1
  y t := (γ t).1.2
  u t := w (asMap F (γ t).1) * cos (γ t).2
  v t := w (asMap F (γ t).1) * sin (γ t).2

def unitRate (r : ℝ) := exp (-r)
def physicalRate (k r : ℝ) := 2*k*exp r

variable {F P : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {γ : Trajectory} {t e z : ℝ}
    {Φ : ℝ → State → State}

lemma components (h : HasDerivAt γ (vector F w (γ z)) z) :
    HasDerivAt (ray F w γ).x ((ray F w γ).u z) z ∧
    HasDerivAt (ray F w γ).y ((ray F w γ).v z) z ∧
    HasDerivAt (fun r => (γ r).2) (w (asMap F (γ z).1) * turn F (γ z)) z := by
  have hp := (ContinuousLinearMap.fst ℝ Point ℝ).hasFDerivAt.comp_hasDerivAt z h
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z hp,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z hp,
    (ContinuousLinearMap.snd ℝ Point ℝ).hasFDerivAt.comp_hasDerivAt z h⟩

lemma ray_speed (F : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (γ : Trajectory) (z : ℝ) :
    (ray F w γ).w z = w (asMap F (γ z).1)^2 := by
  simp only [ray,Cap.Path.w,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]

theorem is_geodesic (hf : Smooth₂ F) (h : HasDerivAt γ (vector F unitRate (γ z)) z) :
    Geodesic F (ray F unitRate γ) z := by
  obtain ⟨hx,hy,hθ⟩ := components h
  have dh := (chain_xy (q := ray F unitRate γ) hf hx hy).neg.exp
  refine ⟨hx,hy,?_,?_,?_⟩
  · convert! dh.fun_mul hθ.cos using 1
    simp only [ray,along,turn,asMap,unitRate,Cap.Path.w,Pi.neg_apply]
    ring
  · convert! dh.fun_mul hθ.sin using 1
    simp only [ray,along,turn,asMap,unitRate,Cap.Path.w,Pi.neg_apply]
    ring
  · rw [ray_speed,unitRate,pow_two,← Real.exp_add,← Real.exp_add]
    simp only [ray,asMap,Real.exp_eq_one_iff]
    ring

lemma unit_smooth : ContDiff ℝ ∞ unitRate := contDiff_id.neg.exp
lemma physical_smooth (k : ℝ) : ContDiff ℝ ∞ (physicalRate k) :=
  contDiff_const.mul contDiff_id.exp

theorem geodesic_flow (d : Data P t e) :
    ∃ Φ, CompleteFlow (vector (metricLog P t e) unitRate) Φ ∧
      ∀ p : State, ∀ z, Geodesic (metricLog P t e)
        (ray (metricLog P t e) unitRate (fun s => Φ s p)) z := by
  obtain ⟨Φ,hΦ⟩ := lifted_flow d unit_smooth
  exact ⟨Φ,hΦ,fun p z => is_geodesic (log_smooth d) (hΦ.motion p z)⟩

end Gases.Surface
