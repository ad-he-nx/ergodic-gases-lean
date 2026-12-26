module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

/-! Physical models, hypotheses and comparison predicates for the selected results. -/
namespace Gases
def Param (t : ℝ) : Prop := -3/5 ≤ t ∧ t ≤ 27/64
def b (u v : ℝ) := 1 + u*v - (u+v)^2/6
def d (u : ℝ) := 1 + u^2/3
def f (u v t : ℝ) := b u v + t/4*(u-v)^2*b u v^3
def bu (u v : ℝ) := (2*v-u)/3
def fu (u v t : ℝ) := bu u v + t/4*(2*(u-v)*b u v^3 + (u-v)^2*3*b u v^2*bu u v)
def fuu (u v t : ℝ) := -1/3 + t/4*(2*b u v^3 + 12*(u-v)*b u v^2*bu u v +
    (u-v)^2*(6*b u v*bu u v^2 - b u v^2))
def Kpiece (u v t : ℝ) := (1-u^2)*(fu u v t^2 - f u v t * fuu u v t) +
    u * f u v t * fu u v t
def K (u v t : ℝ) := Kpiece u v t + Kpiece v u t
def g (x y : ℝ) := x + y - 2*x*y/3
def p (x y t : ℝ) := g x y + t*(1-x)*(1-y)*g x y^3
def px (x y t : ℝ) := (1-2*y/3) + t*(1-y)*(-g x y^3 + (1-x)*3*g x y^2*(1-2*y/3))
def W (x : ℝ) := -1/(2*d (cos x))
def extPhi (x y t : ℝ) := -1/2 * log (f (cos x) (cos y) t)
def lap (F : ℝ → ℝ → ℝ) (x y : ℝ) :=
  deriv (deriv (fun z => F z y)) x + deriv (deriv (fun z => F x z)) y
def gaussian (F : ℝ → ℝ → ℝ) (x y : ℝ) := -exp (-2*F x y) * lap F x y
namespace Pole
abbrev Point := ℝ × ℝ
def r2 (x y : ℝ) := x^2+y^2
def den (t e x y : ℝ) := f (cos (e*x)) (-cos (e*y)) t
def ext (t e x y : ℝ) := -1/2 * log (den t e x y)
end Pole
open Pole
namespace Cap
structure Path where
  x : ℝ → ℝ
  y : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
namespace Path
variable (q : Path)
def w (t : ℝ) := q.u t ^ 2 + q.v t ^ 2
end Path
def cut (a s : ℝ) := smoothTransition ((s-(1+a/8))/(a/8))
def radialSlope (a s : ℝ) :=
  (1-cut a s)*(-2/(1+s)^2) + cut a s*(-1/(2*s)+a/12)
def outside (a s : ℝ) := -1/2*log (a*s) + 1/2*log 2 + a*s/12
def radial (a s : ℝ) :=
  outside a (1+a/4) + ∫ x in (1+a/4)..s, radialSlope a x
def coord (a x y : ℝ) := (x^2+y^2)/a
def disk (a x y : ℝ) := radial a (coord a x y)
end Cap
namespace Pole
structure Replacement (t e : ℝ) (P : ℝ → ℝ → ℝ) : Prop where
  even : ∀ x y, P (-x) y = P x y
  swap : ∀ x y, P x y = P y x
  smooth : ∀ x y, r2 x y ≤ 9 → ContDiffAt ℝ ∞ (fun p : Point => P p.1 p.2) (x,y)
  center : ∀ x y, r2 x y ≤ 1 → P x y = Cap.disk (e^2/4) (e*x) (e*y)
  collar : ∀ x y, r2 x y ∈ Icc (4:ℝ) 9 → P x y = ext t e x y
  curvature : ∀ x y, r2 x y ≤ 4 → (0 ≤ gaussian P x y ↔ r2 x y ≤ 1/4)
  direct : ∀ x y, x ≠ 0 → r2 x y ≤ 4 → x * deriv (fun z => P z y) x < 0
  rotated : ∀ x y, x ≠ 0 → 2*r2 x y ≤ 4 → x * deriv (fun z => P (z+y) (z-y)) x < 0
end Pole
namespace Approx
abbrev Scalar := ℝ → ℝ → ℝ
def Analytic₂ (F : Scalar) : Prop := ∀ p : Point, AnalyticAt ℝ (fun z : Point => F z.1 z.2) p
end Approx

namespace Mechanics
abbrev Plane := ℝ × ℝ
def norm2 (p : Plane) := p.1^2+p.2^2
def half (p : Plane) : Plane := (p.1/2,p.2/2)
def polar (r θ : ℝ) : Plane := (r * cos θ, r * sin θ)
def rH (c A H : ℝ) := √((H+A)/c)
end Mechanics
namespace Dynamics
local instance modelCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev Center := UnitAddTorus (Fin 2)
abbrev Mode := Fin 2 → ℤ
abbrev Momentum := Fin 2 → ℝ
def haar : Measure Center := volume
def dot (n : Mode) (P : Momentum) : ℝ := n 0 * P 0 + n 1 * P 1
structure Line where
  normal : Mode
  nonzero : normal ≠ 0
  offset : ℝ
def Line.carrier (L : Line) := {P : Momentum | dot L.normal P = L.offset}
section
variable {X : Type*} [MeasurableSpace X]
def Preserves (μ : Measure X) (Φ : ℝ → X → X) : Prop :=
  ∀ t, MeasurePreserving (Φ t) μ μ
def SetErgodic (μ : Measure X) (Φ : ℝ → X → X) : Prop :=
  Preserves μ Φ ∧ ∀ s : Set X, MeasurableSet s →
    (∀ t, ∀ᵐ x ∂μ, Φ t x ∈ s ↔ x ∈ s) → (∀ᵐ x ∂μ, x ∈ s) ∨ (∀ᵐ x ∂μ, x ∉ s)
def normalize (μ : Measure X) := (μ univ)⁻¹ • μ
end
end Dynamics
open Dynamics Mechanics
namespace Micro
def wallAxis := (volume : Measure ℝ).restrict (Ioo 0 π)
def intervalBase : Measure Plane := wallAxis.prod wallAxis
def squareBase := haar.prod haar
def angle : Measure ℝ := volume.restrict (Ico 0 (2*π))
def coeff (c : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1/(2*c))
abbrev Pair := Plane × Plane
def combine (Q p : Plane) : Pair := (half Q + p,half Q - p)
def total (a : Pair) : Plane := a.1 + a.2
section
variable {X : Type*} [MeasurableSpace X]
def energy (c : ℝ) (B : X → ℝ) (a : X × Plane) := c * norm2 a.2 - B a.1
def param (c : ℝ) (B : X → ℝ) (E : ℝ) (s : X × ℝ) : X × Plane :=
  (s.1,polar (rH c (B s.1) E) s.2)
def shell (μ : Measure X) (c : ℝ) (B : X → ℝ) (E : ℝ) : Measure (X × Plane) :=
  coeff c • (((μ.restrict {x | -B x < E}).prod angle).map (param c B E))
def pairEnergy (B : X → ℝ) (a : X × Pair) :=
  (norm2 a.2.1 + norm2 a.2.2)/2 - B a.1
def assemble (Q : Plane) (a : X × Plane) : X × Pair :=
  (a.1,combine Q a.2)
def pairShell (μ : Measure X) (B : X → ℝ) (Q : Plane) (E : ℝ) : Measure (X × Pair) :=
  (shell μ 1 B (E - norm2 Q/4)).map (assemble Q)
end
def cartesian (Q : Momentum) : Plane := (Q 0,Q 1)
def Action {X : Type*} (F : ℝ → X → X) : Prop :=
  (∀ x, F 0 x = x) ∧ (∀ s t x, F s (F t x) = F (s+t) x)
end Micro
namespace Surface
def localCoord (e x : ℝ) := arcsin (sin x)/e
def radius (e x y : ℝ) := r2 (localCoord e x) (localCoord e y)
def metricLog (P : ℝ → ℝ → ℝ) (t e x y : ℝ) :=
  if cos x*cos y < 0 ∧ radius e x y ≤ 4 then P (localCoord e x) (localCoord e y)
  else extPhi x y t
def A (P : ℝ → ℝ → ℝ) (t e x y : ℝ) := exp (2*metricLog P t e x y)
structure Data (P : ℝ → ℝ → ℝ) (t e : ℝ) : Prop where
  param : Param t
  scale : e ∈ Ioo (0:ℝ) (π/8)
  cap : Replacement t e P
def V (P : ℝ → ℝ → ℝ) (t e x y : ℝ) := -A P t e x y - W x - W y
def U (P : ℝ → ℝ → ℝ) (t e z w : ℝ) := -A P t e (z+w) (z-w)
abbrev Smooth₂ (F : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : Point => F p.1 p.2)
structure IntervalProperties (V₀ : ℝ → ℝ → ℝ) : Prop where
  wall : ContDiff ℝ ∞ W
  decreasing : StrictAntiOn W (Icc 0 (π/2))
  increasing : StrictMonoOn W (Icc (π/2) π)
  smooth : Smooth₂ V₀
  symmetric : ∀ x y, V₀ x y = V₀ y x
  diagonal : ∀ x, V₀ x x = 0
  ordered : ∀ x y, 0 < x → x < y → y < π →
    0 < deriv (fun z => V₀ z y) x ∧ deriv (fun z => V₀ x z) y < 0
  reversed : ∀ x y, 0 < y → y < x → x < π →
    deriv (fun z => V₀ z y) x < 0 ∧ 0 < deriv (fun z => V₀ x z) y
def axisZero (F : ℝ → ℝ) : Prop :=
  deriv F 0 = 0 ∧ deriv F (π/2) = 0 ∧ deriv F (-(π/2)) = 0
structure SquareProperties (U₀ : ℝ → ℝ → ℝ) : Prop where
  smooth : Smooth₂ U₀
  even : ∀ z w, U₀ (-z) (-w) = U₀ z w
  periodic₁ : ∀ z w, U₀ (z+π) w = U₀ z w
  periodic₂ : ∀ z w, U₀ z (w+π) = U₀ z w
  force₁ : ∀ z w, 0 < |z| → |z| < π/2 → |w| ≤ π/2 → 0 < -z * deriv (fun r => U₀ r w) z
  force₂ : ∀ z w, 0 < |w| → |w| < π/2 → |z| ≤ π/2 → 0 < -w * deriv (fun r => U₀ z r) w
  zeros₁ : ∀ w, axisZero (fun z => U₀ z w)
  zeros₂ : ∀ z, axisZero (fun w => U₀ z w)
def gradX (F : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun z => F z y) x
def gradY (F : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun z => F x z) y
open Cap (Path)
structure Hamilton (B : ℝ → ℝ → ℝ) (c : ℝ) (q : Path) (s : ℝ) : Prop where
  dx : HasDerivAt q.x (2*c*q.u s) s
  dy : HasDerivAt q.y (2*c*q.v s) s
  du : HasDerivAt q.u (gradX B (q.x s) (q.y s)) s
  dv : HasDerivAt q.v (gradY B (q.x s) (q.y s)) s
  energy : c*q.w s - B (q.x s) (q.y s) = 0
def inward (x u : ℝ) : Prop := (x = 0 → 0 ≤ u) ∧ (x = π → u ≤ 0)
def intervalShell (V₀ : ℝ → ℝ → ℝ) : Set (Point × Point) :=
  {z | z.1.1 ∈ Icc 0 π ∧ z.1.2 ∈ Icc 0 π ∧
    inward z.1.1 z.2.1 ∧ inward z.1.2 z.2.2 ∧
    norm2 z.2 / 2 + W z.1.1 + W z.1.2 + V₀ z.1.1 z.1.2 = 0}
def takeCoord {L : ℝ} [Fact (0 < L)] (x : AddCircle L) : ℝ :=
  (AddCircle.measurableEquivIco L 0 x).1
local instance modelPeriod : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
def displacement (a b : Center) : Point :=
  (takeCoord ((a-b) 0)*π, takeCoord ((a-b) 1)*π)
def U_desc (U₀ : ℝ → ℝ → ℝ) (ab : Center × Center) :=
  U₀ (displacement ab.1 ab.2).1 (displacement ab.1 ab.2).2
def projectRel (z : Point) : Center :=
  fun i => if i = 0 then ((z.1/π : ℝ) : UnitAddCircle) else ((z.2/π : ℝ) : UnitAddCircle)
abbrev SquarePhase := (Center × Center) × (Point × Point)
def squareShell (U₀ : ℝ → ℝ → ℝ) (Q : Point) : Set SquarePhase :=
  {z | z.2.1 + z.2.2 = Q ∧
    (norm2 z.2.1 + norm2 z.2.2) / 2 + U_desc U₀ z.1 = norm2 Q / 4}
def atWall (x : ℝ) : Prop := x = 0 ∨ x = π
def regularWallState (z : Point × Point) : Prop :=
  (atWall z.1.1 → ¬atWall z.1.2 ∧ z.2.1 ≠ 0) ∧ (atWall z.1.2 → z.2.2 ≠ 0)
def reflectionLaw (x u : ℝ → ℝ) (s : ℝ) : Prop :=
  HasDerivWithinAt x (u s) (Ioi s) s ∧
  (atWall (x s) → HasDerivWithinAt x (-(u s)) (Iio s) s) ∧
  (¬atWall (x s) → HasDerivAt x (u s) s ∧ ContinuousAt u s)
structure PairMotion (U₀ : ℝ → ℝ → ℝ) (Q : Point) (p q : Path) (s : ℝ) : Prop where
  px : HasDerivAt p.x (p.u s) s
  py : HasDerivAt p.y (p.v s) s
  qx : HasDerivAt q.x (q.u s) s
  qy : HasDerivAt q.y (q.v s) s
  pu : HasDerivAt p.u (-gradX U₀ (p.x s-q.x s) (p.y s-q.y s)) s
  pv : HasDerivAt p.v (-gradY U₀ (p.x s-q.x s) (p.y s-q.y s)) s
  qu : HasDerivAt q.u (gradX U₀ (p.x s-q.x s) (p.y s-q.y s)) s
  qv : HasDerivAt q.v (gradY U₀ (p.x s-q.x s) (p.y s-q.y s)) s
  momentum : (p.u s+q.u s,p.v s+q.v s) = Q
  energy : (p.w s+q.w s)/2 + U₀ (p.x s-q.x s) (p.y s-q.y s) = norm2 Q/4
def particleView (p q : Path) (s : ℝ) : SquarePhase :=
  ((projectRel (p.x s,p.y s),projectRel (q.x s,q.y s)),(p.u s,p.v s),(q.u s,q.v s))
end Surface
namespace General
open Function Surface Micro
open Cap (Path)
def A (F : ℝ → ℝ → ℝ) (x y : ℝ) := exp (2*F x y)
def V (F : ℝ → ℝ → ℝ) (x y : ℝ) := -A F x y - W x - W y
def U (F : ℝ → ℝ → ℝ) (z w : ℝ) := -A F (z+w) (z-w)
def intervalB (F : ℝ → ℝ → ℝ) (q : Plane) :=
  -(W q.1 + W q.2 + V F q.1 q.2)
def squareB (F : ℝ → ℝ → ℝ) (q : Center × Center) :=
  -U_desc (U F) q
def intervalLaw (F : ℝ → ℝ → ℝ) : Measure (intervalShell (V F)) :=
  (Dynamics.normalize (shell intervalBase (1/2) (intervalB F) 0)).comap Subtype.val
def squareLaw (F : ℝ → ℝ → ℝ) (Q : Point) : Measure (squareShell (U F) Q) :=
  (Dynamics.normalize (pairShell squareBase (squareB F) Q (norm2 Q/4))).comap Subtype.val
structure RegularEnergies (F : ℝ → ℝ → ℝ) : Prop where
  interval_access : ∀ q : Plane, q.1 ∈ Icc 0 π → q.2 ∈ Icc 0 π →
    ∃ p : Plane, (q,p) ∈ intervalShell (V F) ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
  square_access : ∀ Q : Plane, ∀ q : Center × Center, ∃ p : Pair, (q,p) ∈ squareShell (U F) Q
  interval_regular : ∀ z ∈ intervalShell (V F),
    Surjective (fderiv ℝ (fun p => energy (1/2) (intervalB F) (z.1,p)) z.2)
  square_regular : ∀ Q z, z ∈ squareShell (U F) Q →
    Surjective (fderiv ℝ (fun p => (total p,pairEnergy (squareB F) (z.1,p))) z.2)
def trajectory {F : ℝ → ℝ → ℝ}
    (I : ℝ → intervalShell (V F) → intervalShell (V F)) (z : intervalShell (V F)) : Path where
  x s := (I s z).1.1.1
  y s := (I s z).1.1.2
  u s := (I s z).1.2.1
  v s := (I s z).1.2.2
structure Physical (F : ℝ → ℝ → ℝ)
    (I : ℝ → intervalShell (V F) → intervalShell (V F))
    (S : ∀ Q : Momentum, ℝ → squareShell (U F) (cartesian Q) → squareShell (U F) (cartesian Q)) :
    Prop where
  interval : IntervalProperties (V F)
  square : SquareProperties (U F)
  levels : RegularEnergies F
  interval_action : Action I
  square_action : ∀ Q, Action (S Q)
  interval_measurable : Measurable (Function.uncurry I)
  square_measurable : ∀ Q, Measurable (Function.uncurry (S Q))
  interval_probability : IsProbabilityMeasure (intervalLaw F)
  square_probability : ∀ Q, IsProbabilityMeasure (squareLaw F Q)
  interval_ergodic : SetErgodic (intervalLaw F) I
  square_invariant : ∀ Q, Preserves (squareLaw F (cartesian Q)) (S Q)
  square_ergodic : ∃ L : Set Line, L.Countable ∧ ∀ Q ∉ ⋃ l ∈ L, l.carrier,
    SetErgodic (squareLaw F (cartesian Q)) (S Q)
  momentum_ae : ∀ᵐ Q : Momentum, SetErgodic (squareLaw F (cartesian Q)) (S Q)
  reflections : ∀ z s, let q := trajectory I z
                       reflectionLaw q.x q.u s ∧ reflectionLaw q.y q.v s
  interior : ∀ z s, let q := trajectory I z
                    ¬atWall (q.x s) → ¬atWall (q.y s) →
                      Hamilton (fun a b => -(W a + W b + V F a b)) (1/2) q s
  regular : ∀ᵐ z ∂intervalLaw F, ∀ s, regularWallState (I s z).1
  finite_contacts : ∀ᵐ z ∂intervalLaw F, ∀ K : Set ℝ, IsCompact K →
    (K ∩ {s | atWall ((trajectory I z).x s) ∨ atWall ((trajectory I z).y s)}).Finite
  particles : ∀ Q z, ∃ p q : Path, ∀ s,
    PairMotion (U F) (cartesian Q) p q s ∧ particleView p q s = (S Q s z).1
  interval_disintegration : ∀ {g : ℝ × (Plane × Plane) → ℝ≥0∞}, Measurable g →
    (∫⁻ a, g (energy (1/2) (intervalB F) a,a) ∂intervalBase.prod volume) =
      ∫⁻ E, ∫⁻ a, g (E,a) ∂shell intervalBase (1/2) (intervalB F) E
  square_disintegration : ∀ {g : Plane × ℝ × ((Center × Center) × Pair) → ℝ≥0∞}, Measurable g →
    (∫⁻ a, g (total a.2,pairEnergy (squareB F) a,a) ∂squareBase.prod volume) =
      ∫⁻ Q, ∫⁻ E, ∫⁻ a, g (Q,E,a) ∂pairShell squareBase (squareB F) Q E
def Realized (F : ℝ → ℝ → ℝ) : Prop := ∃ I S, Physical F I S
end General
namespace CenterTheory
open Micro
open Surface hiding U
open General (U)
open Cap (Path)
abbrev Shell (F : ℝ → ℝ → ℝ) (P : Momentum) :=
  ↥(squareShell (U F) (cartesian P))
abbrev law (F : ℝ → ℝ → ℝ) (P : Momentum) := General.squareLaw F (cartesian P)
structure Motion (F : ℝ → ℝ → ℝ) (P : Momentum)
    (S : ℝ → Shell F P → Shell F P) : Prop where
  properties : SquareProperties (U F)
  action : Action S
  jointly : Measurable (Function.uncurry S)
  preserves : Preserves (law F P) S
  particles : ∀ z, ∃ p q : Path, ∀ s, PairMotion (U F) (cartesian P) p q s ∧
    particleView p q s = (S s z).1
def Irrational (P : Momentum) := ∀ n : Mode, n ≠ 0 → dot n P ≠ 0
def scaled (F : ℝ → ℝ → ℝ) (c : ℝ) (x y : ℝ) := F x y + log c
def Good (F : ℝ → ℝ → ℝ) (P : Momentum) :=
  ∃ S : ℝ → Shell F P → Shell F P, Motion F P S ∧ SetErgodic (law F P) S
def PrescribedStrength (F : ℝ → ℝ → ℝ) : Prop :=
  General.Realized F ∧
    ∀ P : Momentum, ((∃ c > (0:ℝ), Good (scaled F c) P) ↔ Irrational P) ∧
    (Irrational P → {c : ℝ | 0 < c ∧ ¬Good (scaled F c) P}.Countable) ∧
    ∀ c : ℝ, 0 < c →
      U (scaled F c) = (fun x y => c^2 * U F x y) ∧
      (Approx.Analytic₂ (U F) → Approx.Analytic₂ (U (scaled F c))) ∧
      (∃ S, Motion (scaled F c) P S)
end CenterTheory
end Gases

/-! Pair potentials for three particles. -/
namespace PairSums
abbrev Plane := ℝ × ℝ
def dot (p q : Plane) := p.1*q.1 + p.2*q.2
def cap (C a : ℝ) (p : Plane) := Real.exp (2*C+4/(1+dot p p / a))
abbrev Triple := ℝ × ℝ × ℝ
def center (m₁ m₂ m₃ : ℝ) (x : Triple) : ℝ :=
  m₁*x.1 + m₂*x.2.1 + m₃*x.2.2
def massDot (m₁ m₂ m₃ : ℝ) (x y : Triple) : ℝ :=
  m₁*x.1*y.1 + m₂*x.2.1*y.2.1 + m₃*x.2.2*y.2.2
structure Frame (m₁ m₂ m₃ : ℝ) (B : Plane →ₗ[ℝ] Triple) : Prop where
  zeroCenter : ∀ X, center m₁ m₂ m₃ (B X) = 0
  isometric : ∀ X Y, massDot m₁ m₂ m₃ (B X) (B Y) = dot X Y
def pairJacobi (E : ℝ) (V₁ V₂ V₃ : ℝ → ℝ) (q : Triple) : ℝ :=
  E - (V₁ (q.2.1-q.2.2) + V₂ (q.2.2-q.1) + V₃ (q.1-q.2.1))
def Same (k : ℕ) (A : Plane → ℝ) (C a : ℝ) : Prop :=
  ∀ p : Plane, dot p p = a → iteratedFDeriv ℝ k A p = iteratedFDeriv ℝ k (cap C a) p
def Through (n : ℕ) (A : Plane → ℝ) (C a : ℝ) : Prop :=
  ∀ k ≤ n, Same k A C a
namespace Tie
structure Profile (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  even : ∀ x, f (-x) = f x
  periodic : Function.Periodic f (2 * π)
  increasing : StrictMonoOn f (Ioo 0 π)
def factor (E : ℝ) (f g h : ℝ → ℝ) (u v : ℝ) : ℝ :=
  E + f u + g v + h (v - u)
def du (F : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ := deriv (fun s => F s v) u
def dv (F : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ := deriv (F u) v
def laplace (a b c : ℝ) (F : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  a * du (du F) u v + b * dv (du F) u v + c * dv (dv F) u v
def logFactor (E : ℝ) (f g h : ℝ → ℝ) (u v : ℝ) : ℝ :=
  log (factor E f g h u v)
def Positive (E : ℝ) (f g h : ℝ → ℝ) : Prop :=
  ∀ u v, 0 < factor E f g h u v
def flux (a b c : ℝ) (F : ℝ → ℝ → ℝ) (v : ℝ) : ℝ :=
  (b - a) * du F π v + c * dv F π v
def massLaplacian (m₁ m₂ m₃ : ℝ) (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  laplace (m₁⁻¹ + m₂⁻¹) (2 * m₂⁻¹) (m₂⁻¹ + m₃⁻¹) F
def curvature (m₁ m₂ m₃ E : ℝ) (f g h : ℝ → ℝ) (u v : ℝ) : ℝ :=
  -massLaplacian m₁ m₂ m₃ (logFactor E f g h) u v / (2 * factor E f g h u v)
def liftShape (F : ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := F (x-y) (z-y)
def particleLaplace (m₁ m₂ m₃ : ℝ) (H : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  m₁⁻¹ * deriv (deriv (fun s => H s y z)) x +
  m₂⁻¹ * deriv (deriv (fun s => H x s z)) y +
  m₃⁻¹ * deriv (deriv (fun s => H x y s)) z
def periodIntegral (F : ℝ → ℝ → ℝ) (u : ℝ) : ℝ := ∫ v in (0:ℝ)..2*π, F u v
end Tie
end PairSums

namespace ErgodicGases
section
open Gases Gases.Surface
open Gases.Approx (Analytic₂)

def diagonalFactor (X Y T : ℝ) : ℝ :=
  let base6 := 6 + 4*X*Y - X^2 - Y^2
  let b0 := 5*X^4 - 11*X^3*Y + 7*X^2*Y^2 + 12*X^2 - X*Y^3 + 12*X*Y + 72
  let b1 := 9*X^6 - 35*X^5*Y + 40*X^4*Y^2 + 24*X^4 - 26*X^3*Y^3 -
    96*X^3*Y + 9*X^2*Y^4 + 24*X^2*Y^2 + 36*X^2 - X*Y^5 + 12*X*Y^3 -
    270*X*Y + 126*Y^2 - 108
  (20736*b0 + 288*T*base6^2*b1 + T^2*X*(X-Y)^3*base6^6) / 2239488

end
end ErgodicGases

/-! Finite ring gas, equilibrium and preparation estimates. -/
namespace Gases.RingGas
open Metric ProbabilityTheory
variable {n k : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev State (n : ℕ) := Vec n × Vec n
def W (x : ℝ) : ℝ := cos (2*x) - cos x
def K (κ x : ℝ) : ℝ := κ * (2 * sin (2*x) - sin x)
def acc (κ : ℝ) (x : Vec n) : Vec n :=
  fun i => (n:ℝ)⁻¹ * ∑ j, K κ (x i - x j)
def momentum (p : State n) := ∑ i, p.2 i
def potential (κ : ℝ) (x : Vec n) :=
  (n:ℝ)⁻¹ * (∑ i, ∑ j, κ * W (x i - x j)) / 2
def energy (κ : ℝ) (p : State n) :=
  (∑ i, p.2 i ^ 2) / 2 + potential κ p.1
def shell (κ : ℝ) (n : ℕ) : Set (State n) :=
  {p | momentum p = 0 ∧ energy κ p = (n:ℝ)/2}
structure Motion (κ : ℝ) (γ : ℝ → State n) : Prop where
  dx : ∀ t, HasDerivAt (fun u => (γ u).1) (γ t).2 t
  dv : ∀ t, HasDerivAt (fun u => (γ u).2) (acc κ (γ t).1) t
def Small (κ : ℝ) : Prop := 0 < κ ∧ κ ≤ 1/100
abbrev Angle := AddCircle (2*π)
abbrev Positions (n : ℕ) := Fin n → Angle
abbrev Gas (n : ℕ) := Positions n × Vec n
instance anglePos : Fact (0 < 2*π) := ⟨by positivity⟩
def wrap (x : Vec n) : Positions n := fun i => x i
def cover (p : State n) : Gas n := (wrap p.1,p.2)
def lift (x : Positions n) : Vec n :=
  fun i => (AddCircle.measurableEquivIco (2*π) 0 (x i)).1
def sectionMap (p : Gas n) : State n := (lift p.1,p.2)
def J (p : Gas n) : Angle := ∑ i, p.1 i
def level (κ : ℝ) (n : ℕ) : Set (Gas n) := sectionMap ⁻¹' shell κ n
def mode (x : Vec n) (k θ : ℝ) : ℝ := (n:ℝ)⁻¹ * ∑ i, cos (k*x i + θ)
def power (x : Vec n) (k : ℝ) := mode x k 0 ^ 2 + mode x k (-(π/2)) ^ 2
def contrast (x : Vec n) := power x 2 - power x 1
def available (κ : ℝ) (x : Vec n) := 1 - κ * contrast x
def projectV (κ : ℝ) (x a : Vec n) : Vec n :=
  fun i => √((n:ℝ) * available κ x) * a i
def uniform (n : ℕ) : Measure (Positions n) :=
  Measure.pi (fun _ => (AddCircle.haarAddCircle : Measure Angle))
def weight (κ : ℝ) (x : Positions n) : ℝ≥0∞ :=
  ENNReal.ofReal ((available κ (lift x)) ^ (((n:ℝ)-3)/2))
def massPos (κ : ℝ) (n : ℕ) : Measure (Positions n) := (uniform n).withDensity (weight κ)
def positionsLaw (κ : ℝ) (n : ℕ) : Measure (Positions n) :=
  ((massPos κ n) univ)⁻¹ • massPos κ n
def spin (n : ℕ) (a : Angle) : Positions n := fun _ => a
def Hyper (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∑ i, x i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i, (x+y) i = 0
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (show (∑ i, x i) = 0 from hx)
      (show (∑ i, y i) = 0 from hy)).trans (zero_add _)
  zero_mem' := by simp
  smul_mem' r x hx := by
    change (∑ i, r * x i) = 0
    rw [← Finset.mul_sum,show (∑ i, x i) = 0 from hx,mul_zero]
def diskLaw (n : ℕ) : Measure (Hyper n) :=
  let B : Set (Hyper n) := ball 0 1
  (volume B)⁻¹ • volume.restrict B
def sample (κ : ℝ) (p : Positions n × Hyper n) : Gas n :=
  (p.1,projectV κ (lift p.1) (fun i => p.2.val i / ‖p.2‖))
def shellLaw (κ : ℝ) (n : ℕ) : Measure (Gas n) :=
  ((positionsLaw κ n).prod (diskLaw n)).map (sample κ)
def rotateGas (a : Angle) (p : Gas n) : Gas n := (spin n a + p.1,p.2)
def angleRoot (n : ℕ) (a : Angle) : Angle :=
  (((AddCircle.measurableEquivIco (2*π) (-π) a).val / n : ℝ) : Angle)
def tune (γ : Angle) (p : Gas n) := rotateGas (angleRoot n (γ-J p)) p
def conditioned (κ : ℝ) (n : ℕ) (γ : Angle) := (shellLaw κ n).map (tune γ)
def Z (p : Gas n) (k : ℕ) : ℂ :=
  (((n:ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, Complex.exp (((k * lift p.1 i : ℝ) : ℂ) * Complex.I)
def relabel (σ : Equiv.Perm (Fin n)) (p : Gas n) : Gas n := (p.1 ∘ σ,p.2 ∘ σ)
def sampleDistinct {k n : ℕ} (f : (Fin k → Fin n) → ℝ) : ℝ :=
  (Fintype.card (Fin k ↪ Fin n) : ℝ)⁻¹ * ∑ i : Fin k ↪ Fin n, f i
def observe (F : (Fin k → Angle × ℝ) → ℝ) (p : Gas n) (i : Fin k → Fin n) :=
  F (fun a => (p.1 (i a), p.2 (i a)))
namespace Maxwell
abbrev Particle := Angle × ℝ
abbrev normal : Measure ℝ := gaussianReal 0 1
abbrev angular : Measure Angle := AddCircle.haarAddCircle
def equilibrium : Measure Particle := angular.prod normal
def avg (g : Vec n) := (∑ i, g i) / (n:ℝ)
def label (p : Gas n) (i : Fin n) : Particle := (p.1 i,p.2 i)
def cost (x y : Particle) : ℝ := dist x.1 y.1 + dist x.2 y.2
def FirstMoment (μ : Measure Particle) := Integrable (fun p : Particle => |p.2|) μ
structure Transport (n : ℕ) (μ : Measure Particle) where
  row : Fin n → Measure Particle
  prob : ∀ i, IsProbabilityMeasure (row i)
  total : ∑ i, row i = (n:ℝ≥0∞) • μ
def Transport.price (P : Transport n μ) (p : Gas n) :=
  avg fun i => ∫ y, cost (label p i) y ∂P.row i
def wasserstein (μ : Measure Particle) (p : Gas n) := ⨅ P : Transport n μ, P.price p
def cosine (x : Angle) := cos ((AddCircle.equivIco (2*π) 0 x).1)
def Reads (F : (Fin k → Particle) → ℝ) (B L : ℝ) : Prop :=
  (∀ x, |F x| ≤ B) ∧ (0 < L) ∧
  ∀ x y, |F x - F y| ≤ L * ∑ i, cost (x i) (y i)
def iid (k : ℕ) := Measure.pi (fun _ : Fin k => equilibrium)
def Exchangeable (ρ : Measure (Gas n)) :=
  ∀ σ : Equiv.Perm (Fin n), MeasurePreserving (relabel σ) ρ ρ
def preparedLaw (ρ : Measure (Gas n)) (s : Set (Gas n)) :=
  (ρ s)⁻¹ • ρ.restrict s
structure Ensemble (s : Set (Gas n)) (ρ : Measure (Gas n)) : Prop where
  probability : IsProbabilityMeasure ρ
  exchange : Exchangeable ρ
  support : ∀ᵐ p ∂ρ, p ∈ s
def Prediction (k : ℕ) (B L δ : ℝ) (p : Gas n) : Prop :=
  wasserstein equilibrium p < δ ∧
  ∀ F : (Fin k → Particle) → ℝ, Reads F B L →
    |sampleDistinct (observe F p) - ∫ y, F y ∂iid k| < δ
def crossing (density : ℝ) (n : ℕ) := (n:ℝ)/(2*π*density)
def window (n : ℕ) := (n:ℝ)^(1/3:ℝ)/8
def rate (n : ℕ) (t : ℝ) := 1300*(1/(1+t)+(n:ℝ)^(-(1/12:ℝ)))
namespace Long
def extent (α : ℝ) (n : ℕ) := (n:ℝ)^α/8
end Long
namespace Dyadic
def exponent (α : ℝ) := max (1/2-5*α/4) ((1-α)/5)
def bound (α : ℝ) (n : ℕ) (t : ℝ) :=
  16000*(1/(1+t)+(n:ℝ)^(-exponent α))
def densityScale (n : ℕ) := 1024*log (n:ℝ)
def endpoint (n : ℕ) := (n:ℝ)/(256*(densityScale n)^5)
def error (n : ℕ) (t : ℝ) := 5804/densityScale n + 138/(1+t)
end Dyadic
end Maxwell
namespace Scattering
open Maxwell
def radius (n : ℕ) := (n : ℝ)^(-(1/8:ℝ))
def ballSet (μ : Measure Particle) (κ : ℝ) (n : ℕ) :=
  {p : Gas n | p ∈ level κ n ∧ wasserstein μ p < radius n}
def choiceLaw (κ : ℝ) (μ : Measure (Gas n)) :=
  μ = shellLaw κ n ∨ (∃ γ, μ = conditioned κ n γ)
def SmoothDensity (B : ℝ) (μ : Measure Particle) : Prop :=
  ∃ f : Particle → ℝ, Continuous f ∧ (∀ y, 0 < f y) ∧
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => f ((z.1:Angle),z.2)) ∧
    (∀ y, f y ≤ 8 * exp (B * |y.2|) * gaussianPDFReal 0 1 y.2) ∧
    μ = (angular.prod volume).withDensity (fun y => ENNReal.ofReal (f y))
end Scattering
end Gases.RingGas

namespace ErgodicGases
open Gases Gases.RingGas Gases.RingGas.Maxwell Gases.RingGas.Scattering
open Metric ProbabilityTheory
variable {κ ε : ℝ} {n : ℕ}

abbrev DynamicsFamily := (n : ℕ) → [NeZero n] → ℝ → Gas n → Gas n

def RingDynamics (κ : ℝ) (Φ : DynamicsFamily) : Prop :=
  ∀ n : ℕ, ∀ [NeZero n],
    (∀ p : State n, ∃ γ : ℝ → State n, γ 0 = p ∧ Motion κ γ ∧
      ∀ t, Φ n t (cover p) = cover (γ t)) ∧
    (∀ p, Φ n 0 p = p) ∧ (∀ s t p, Φ n s (Φ n t p) = Φ n (s+t) p) ∧
    Continuous (fun z : ℝ × Gas n => Φ n z.1 z.2)

def Predictions (κ : ℝ) (Φ : DynamicsFamily) (S : ∀ n : ℕ, Set (Gas n)) (b : ℕ → ℝ) : Prop :=
  ∀ density : ℝ, 0 < density →
  ∀ a : ℕ → ℝ, Tendsto a atTop atTop → (∀ᶠ n in atTop, a n ≤ b n) →
  ∀ k : ℕ, ∀ B L δ : ℝ, 0 < δ →
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    let scale := crossing density n
    let I := Icc (scale * a n) (scale * b n)
    (∀ p ∈ S n, ∀ t ∈ I, Prediction k B L δ (Φ n (t/scale) p)) ∧
    ∀ ρ : Measure (Gas n), choiceLaw κ ρ →
      Ensemble (S n) (preparedLaw ρ (S n)) ∧
      ∀ t ∈ I, ∀ i : Fin k ↪ Fin n, ∀ F, Reads F B L →
        |(∫ p, observe F (Φ n (t/scale) p) i ∂preparedLaw ρ (S n)) -
          ∫ y, F y ∂iid k| < δ

def FixedPreparation (κ : ℝ) (Φ : DynamicsFamily) (ε : ℝ) (μ : Measure Particle) : Prop :=
  IsProbabilityMeasure μ ∧ FirstMoment μ ∧
  Scattering.SmoothDensity (κ*ε) μ ∧ (∫ p, p.2 ∂μ) = 0 ∧ ε/3 ≤ (∫ p, cosine p.1 ∂μ) ∧
  (∀ c : ℝ, c < 1/8 → Predictions κ Φ (ballSet μ κ) (fun n => c * log (n:ℝ))) ∧
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    IsOpen {p : level κ n | p.val ∈ ballSet μ κ n} ∧
    (∀ ρ : Measure (Gas n), choiceLaw κ ρ →
      ENNReal.ofReal (exp (-5*n)) ≤ ρ (ballSet μ κ n) ∧
      ρ (ballSet μ κ n) ≤ ENNReal.ofReal (128*exp (-(n:ℝ)*ε^2/128))) ∧
    ∀ p ∈ ballSet μ κ n, ∀ t : ℝ, 0 ≤ t →
      wasserstein equilibrium (Φ n t p) ≤ Scattering.radius n * exp t + 137*ε/(1+t) ∧
      ‖Z (Φ n t p) 1‖ ≤ Scattering.radius n * exp t + ε * exp (-t)

def EquilibriumLaw (κ : ℝ) (Φ : DynamicsFamily) : Prop :=
  (∀ n : ℕ, ∀ [NeZero n], 2 ≤ n →
    IsProbabilityMeasure (shellLaw κ n) ∧
    (∀ᵐ p ∂shellLaw κ n, p ∈ level κ n) ∧
    Dynamics.Preserves (shellLaw κ n) (Φ n) ∧
    ¬ Dynamics.SetErgodic (shellLaw κ n) (Φ n) ∧
    ∀ ν : Measure (Gas n), (∀ᵐ p ∂ν, p ∈ level κ n) → Dynamics.SetErgodic ν (Φ n) →
      ∃ B : Set (Gas n), MeasurableSet B ∧ shellLaw κ n B = 0 ∧ ∀ᵐ p ∂ν, p ∈ B) ∧
  (∀ d : ℝ, 0 < d →
    Tendsto (fun n => shellLaw κ n {p | d ≤ wasserstein equilibrium p}) atTop (𝓝 0) ∧
    Tendsto (fun n => ⨆ γ : RingGas.Angle, conditioned κ n γ {p | d ≤ wasserstein equilibrium p})
      atTop (𝓝 0))

def CubeRootPreparation (κ : ℝ) (Φ : DynamicsFamily) (ε : ℝ) [NeZero n] (U : Set (Gas n)) : Prop :=
  IsOpen U ∧
  (∀ σ : Equiv.Perm (Fin n), ∀ p : Gas n, relabel σ p ∈ U ↔ p ∈ U) ∧
  (∀ μ : Measure (Gas n), choiceLaw κ μ →
    ENNReal.ofReal (exp (-((200+10*|log ε|)/8)*(n:ℝ)^(4/3:ℝ))) ≤ μ (U ∩ level κ n) ∧
    μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-((n:ℝ)^(4/3:ℝ))/16))) ∧
  ∀ p ∈ U, ε/3 < (Z p 1).re ∧
    ∀ t ∈ Icc 0 (window n),
      ‖Z (Φ n t p) 1‖ + ‖Z (Φ n t p) 2‖ ≤ 16*exp (-t) ∧
      wasserstein equilibrium (Φ n t p) ≤ rate n t

def RelaxationWindow (κ : ℝ) (Φ : DynamicsFamily) (ε T : ℝ) (err : ℝ → ℝ)
    [NeZero n] (U : Set (Gas n)) : Prop :=
  IsOpen U ∧
  (∀ σ : Equiv.Perm (Fin n), ∀ p : Gas n, relabel σ p ∈ U ↔ p ∈ U) ∧
  (∀ μ : Measure (Gas n), Scattering.choiceLaw κ μ →
    ENNReal.ofReal (exp (-(200+10*|log ε|)*n*T)) ≤ μ (U ∩ level κ n) ∧
    μ (U ∩ level κ n) ≤ ENNReal.ofReal (exp (-(n:ℝ)*T/2))) ∧
  ∀ p ∈ U, ε/3 < (Z p 1).re ∧
    ∀ t ∈ Icc 0 T,
      ‖Z (Φ n t p) 1‖ + ‖Z (Φ n t p) 2‖ ≤ 16*exp (-t) ∧
      wasserstein equilibrium (Φ n t p) ≤ err t

def WindowPreparation (κ : ℝ) (Φ : DynamicsFamily) (ε : ℝ) (T : ℕ → ℝ) (err : ℕ → ℝ → ℝ) : Prop :=
  ∃ U : ∀ n : ℕ, Set (Gas n),
    (∀ᶠ n in atTop, ∀ [NeZero n], RelaxationWindow κ Φ ε (T n) (err n) (U n)) ∧
    Predictions κ Φ (fun n => U n ∩ level κ n) T

def WindowExponents (κ : ℝ) (Φ : DynamicsFamily) : Set ℝ :=
  {α | 0 < α ∧ ∃ c A δ : ℝ, 0 < c ∧ 0 < A ∧ 0 < δ ∧
    ∃ᶠ n : ℕ in atTop, ∃ _hn : NeZero n, ∃ p ∈ level κ n, δ ≤ ‖Z p 1‖ ∧
      ∀ t ∈ Icc 0 (c*(n:ℝ)^α),
        ‖Z (Φ n t p) 1‖ + ‖Z (Φ n t p) 2‖ ≤ A*exp (-t)}

end ErgodicGases

namespace ErgodicGases
section
open Gases Gases.Surface
open Gases.Approx (Analytic₂)

theorem two_particle_gases {t : ℝ} (ht : -3/5 ≤ t ∧ t ≤ 27/64) :
    (∀ x, AnalyticAt ℝ W x) ∧
    ∀ M : ℝ, ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P : ℝ → ℝ → ℝ,
      Data P t e ∧ General.Realized (metricLog P t e) ∧
      V P t e π 0 < -M ∧ U P t e (π/2) (π/2) < -M ∧
      ∃ F : ℕ → ℝ → ℝ → ℝ, ∀ᶠ n in atTop, Analytic₂ (General.V (F n)) ∧
        Analytic₂ (General.U (F n)) ∧ General.Realized (F n) ∧
        General.V (F n) π 0 < -M ∧ General.U (F n) (π/2) (π/2) < -M := by
  sorry

theorem polynomial_bounds {u v t x y : ℝ} (ht : Param t)
    (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    f u u t = d u ∧ deriv (fun z => f z u t) u = u/3 ∧
    (1+u*v)^2/100 ≤ K u v t ∧
    deriv (fun z => f z v t) u * d u^2 - (u/3)*f u v t^2 = (v-u)*diagonalFactor u v t ∧
    (1-u*v)/20 ≤ diagonalFactor u v t ∧
    1/4 ≤ deriv (fun z => p z y t) x ∧ 1/4 ≤ deriv (fun z => p x z t) y := by
  sorry

theorem prescribed_momentum {F : ℝ → ℝ → ℝ} (h : General.Realized F) :
    CenterTheory.PrescribedStrength F := by
  sorry

end

section
open PairSums
variable {a m₁ m₂ m₃ : ℝ} {B : Plane →ₗ[ℝ] Triple}

theorem local_obstruction (ha : 0 < a) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hB : Frame m₁ m₂ m₃ B) (q : Triple) (E C : ℝ) {V₁ V₂ V₃ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ ∞ V₁) (hV₂ : ContDiff ℝ ∞ V₂) (hV₃ : ContDiff ℝ ∞ V₃) :
    ¬ Same 3 (fun X => pairJacobi E V₁ V₂ V₃ (q+B X)) C a ∧
    (Same 2 (fun X => pairJacobi E V₁ V₂ V₃ (q+B X)) C a → m₁ = m₂ ∧ m₂ = m₃) := by
  sorry

theorem equal_mass_sharpness (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hB : Frame m₁ m₂ m₃ B) (ha : 0 < a) (hs : a < m₁/2) (C : ℝ) :
    (∃ V : ℝ → ℝ, ContDiff ℝ ∞ V ∧ Function.Periodic V (2*π) ∧ (∀ t, V (-t) = V t) ∧
      Through 2 (fun X => pairJacobi 0 V V V (B X)) C a ∧
      ¬ Same 3 (fun X => pairJacobi 0 V V V (B X)) C a) ↔ m₁ = m₂ ∧ m₂ = m₃ := by
  sorry

open PairSums.Tie

theorem global_obstruction {E : ℝ} {f g h : ℝ → ℝ}
    (hf : Profile f) (hg : Profile g) (hh : Profile h) (hp : Positive E f g h)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    (∀ x y z, particleLaplace m₁ m₂ m₃ (liftShape (logFactor E f g h)) x y z =
      massLaplacian m₁ m₂ m₃ (logFactor E f g h) (x-y) (z-y)) ∧
    deriv (deriv (periodIntegral (logFactor E f g h))) π < 0 ∧
    (∫ v in (0:ℝ)..2*π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) π v) < 0 ∧
    (∃ v ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) π v < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h π v) ∧
    (∃ u ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) u π < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h u π) ∧
    (∃ s ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) (-s) (π-s) < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h (-s) (π-s)) := by
  sorry

end
end ErgodicGases

namespace ErgodicGases
open Gases Gases.RingGas Gases.RingGas.Maxwell Gases.RingGas.Scattering
open Metric ProbabilityTheory
variable {κ ε : ℝ} {n : ℕ}

theorem ring_equilibration (hk : Small κ) (he : 0 < ε) (hh : ε ≤ 1/2) :
    ∃ Φ : DynamicsFamily, RingDynamics κ Φ ∧
    EquilibriumLaw κ Φ ∧ (∃ μ, FixedPreparation κ Φ ε μ) ∧
    (∃ U : ∀ n : ℕ, Set (Gas n),
      (∀ᶠ n in atTop, ∀ [NeZero n], CubeRootPreparation κ Φ ε (U n)) ∧
      Predictions κ Φ (fun n => U n ∩ level κ n) window) ∧
    (∀ α ∈ Ioo (0:ℝ) 1, WindowPreparation κ Φ ε (Long.extent α) (Dyadic.bound α)) ∧
    WindowPreparation κ Φ ε Dyadic.endpoint Dyadic.error ∧ IsLUB (WindowExponents κ Φ) 1 := by
  sorry

end ErgodicGases
