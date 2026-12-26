module

public import Gases.Models

public import Gases.Curvature
public import Gases.Periodic

@[expose] public section
/-! The global smooth construction, with no dynamical assumptions. The
functions are specified on the universal covers, with periods stated explicitly. -/
noncomputable section
namespace Gases.Surface
open Set Real Filter Topology Pole
open scoped ContDiff

structure MetricProperties (P : ℝ → ℝ → ℝ) (t e : ℝ) : Prop where
  smooth : Smooth₂ (A P t e)
  positive : ∀ x y, 0 < A P t e x y
  first_period : ∀ x y, A P t e (x+2*π) y = A P t e x y
  second_period : ∀ x y, A P t e x (y+2*π) = A P t e x y
  reflected : ∀ x y, A P t e (-x) y = A P t e x y ∧ A P t e x (-y) = A P t e x y
  shift : ∀ x y, A P t e (x+π) (y+π) = A P t e x y
  curvature : ∀ x y, 0 ≤ gaussian (metricLog P t e) x y ↔
    cos x * cos y < 0 ∧ radius e x y ≤ 1/4
  profile : ∀ x y, cos x * cos y < 0 → radius e x y ≤ 1 →
    metricLog P t e x y = Cap.disk (e^2/4) (arcsin (sin x)) (arcsin (sin y))
  interval : ∀ x y, W x + W y + V P t e x y = -A P t e x y
  square : ∀ z w, U P t e z w = -A P t e (z+w) (z-w)

variable {P : ℝ → ℝ → ℝ} {e t : ℝ}

theorem interval_properties (d : Data P t e) : IntervalProperties (V P t e) := by
  refine ⟨wall_smooth,wall_decreases,wall_increases,V_smooth d,V_swap d,V_diagonal d,
    fun _ _ => interval_signs d,?_⟩
  intro x y hy hyx hx
  rw [show (fun z => V P t e z y) = fun z => V P t e y z from funext (fun z => V_swap d z y),
      show (fun z => V P t e x z) = fun z => V P t e z x from funext (fun z => V_swap d x z)]
  exact (interval_signs d hy hyx hx).symm

theorem square_properties (d : Data P t e) : SquareProperties (U P t e) := by
  refine ⟨U_smooth d,fun z w => ?_,U_period d,U_period₂ d,fun _ _ => square_first d,
    fun _ _ => square_second d,U_zeros d,?_⟩
  · rw [U_even d,U_even₂ d]
  · intro z
    rw [show (fun w => U P t e z w) = fun w => U P t e w z from funext (fun w => U_swap d z w)]
    exact U_zeros d z

theorem metric_properties (d : Data P t e) : MetricProperties P t e := by
  refine ⟨A_smooth d,A_pos P t e,periodic P t e,?_,fun x y => ⟨reflect d x y,reflect₂ d x y⟩,
    translate d,curvature_locus d,fun _ _ => exact_core d,total_potential P t e,fun _ _ => rfl⟩
  intro x y
  rw [swap d,periodic,swap d]

/-- Every parameter in the closed interval works for all sufficiently small
positive ε. This statement concerns the potentials and curvature only. -/
theorem smooth_construction (ht : Param t) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P : ℝ → ℝ → ℝ, Data P t e ∧ MetricProperties P t e ∧
      IntervalProperties (V P t e) ∧ SquareProperties (U P t e) := by
  filter_upwards [data_exists ht] with e h
  obtain ⟨Q,d⟩ := h
  exact ⟨Q,d,metric_properties d,interval_properties d,square_properties d⟩

end Gases.Surface
