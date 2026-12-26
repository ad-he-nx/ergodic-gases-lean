module

public import Gases.New.WindingJacobianBound
public import Gases.New.WindingDensity

@[expose] public section
/-! A uniform likelihood estimate on the perturbed initial distribution.
No exact area-preservation assumption is needed for this estimate. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Change
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

theorem gaussian_shift_bound (u v B : ℝ) (e : |u-v| ≤ B) :
    gaussianPDFReal 0 1 u ≤ exp (B*|v|) * gaussianPDFReal 0 1 v := by
  have t : -(v*(u-v)) ≤ |v| * B :=
    calc
      _ ≤ |v*(u-v)| := neg_le_abs _
      _ = |v| * |u-v| := abs_mul _ _
      _ ≤ |v| * B := mul_le_mul_of_nonneg_left e (abs_nonneg _)
  have h : -(u-0)^2 / (2*1) ≤ B*|v| + -(v-0)^2 / (2*1) := by
    nlinarith [sq_nonneg (u-v)]
  simp only [gaussianPDFReal,NNReal.coe_one]
  rw [mul_left_comm (exp _),←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity)

theorem initial_bound {ε : ℝ} (he : |ε| < 1) (p : Particle) :
    initial ε p ≤ 2 * gaussianPDFReal 0 1 p.2 := by
  have q (x : Angle) : |ε*cosine x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cosine_le x)).trans he.le
  unfold initial
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg _ _ _)
  unfold shifted density
  linarith [(abs_le.mp (q (p.1-((0*p.2:ℝ):Angle)))).2]

theorem likelihood_bound {ε B : ℝ} (he : |ε| < 1) {U : Plane → Plane}
    (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U) (h : ∀ x, |(U x).2| ≤ B)
    {g : Particle → ℝ} (formula : ∀ x, initial ε (wrap x) = jac U x * g (wrap (move U x)))
    (y : Particle) : g y ≤ 8 * exp (B * |y.2|) * gaussianPDFReal 0 1 y.2 := by
  obtain ⟨x,hx⟩ := onto l (pick y)
  have e : wrap (move U x) = y := by rw [hx,wrap_pick]
  have z : y.2 = x.2 + (U x).2 := by rw [←e]; rfl
  have d : |x.2-y.2| ≤ B := by rw [z,sub_add_cancel_left,abs_neg]; exact h x
  have k := formula x
  rw [e] at k
  have L := (initial_bound he (wrap x)).trans
    (mul_le_mul_of_nonneg_left (gaussian_shift_bound _ _ _ d) zero_le_two)
  have t := mul_le_mul_of_nonneg_right (jac_lower s l x)
    (show 0 ≤ 8 * exp (B*|y.2|) * gaussianPDFReal 0 1 y.2 from
      mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _))
  apply le_of_mul_le_mul_left _ (jac_pos s l x)
  linarith

end Gases.RingGas.Maxwell.Change

namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

/-- Uniform likelihood relative to the standard Maxwellian for a
correction of velocity at most `B`. -/
theorem smooth_push_bound {ε B : ℝ} (he : |ε| < 1) (U : ℝ × ℝ → ℝ × ℝ)
    (s : ContDiff ℝ ∞ U) (l : LipschitzWith (1/2) U)
    (p : ∀ x v : ℝ, U (x+2*π,v) = U (x,v)) (h : ∀ z, |(U z).2| ≤ B)
    (Φ : Particle → Particle)
    (eq : ∀ x v : ℝ, Φ ((x:Angle),v) = (((x+(U (x,v)).1:ℝ):Angle),v+(U (x,v)).2)) :
    ∃ f : Particle → ℝ, Continuous f ∧ (∀ y, 0 < f y) ∧
      ContDiff ℝ ∞ (fun z : ℝ × ℝ => f ((z.1:Angle),z.2)) ∧
      (∀ y, f y ≤ 8 * exp (B * |y.2|) * gaussianPDFReal 0 1 y.2) ∧
      (freeLaw ε 0).map Φ = (angular.prod volume).withDensity (fun y => ENNReal.ofReal (f y)) := by
  rw [Change.initial_law]
  have P : Function.Periodic U Change.period := by
    rintro ⟨x,v⟩
    simp [Change.period,Prod.mk_add_mk,p]
  obtain ⟨f,c,q,d,w,m⟩ := Change.smooth_change s l P (Φ:=Φ) (fun z => eq z.1 z.2)
    (Change.initial_smooth ε) (Change.initial_pos he)
  exact ⟨f,c,q,d,Change.likelihood_bound he s l h w,m⟩

end Gases.RingGas.Maxwell
