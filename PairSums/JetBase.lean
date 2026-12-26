module

public import Gases.Models

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace PairSums

def rot (p : Plane) : Plane := (-p.2,p.1)

def ridge (u : Plane) (g : ℝ → ℝ) (p : Plane) := g (dot u p)

def D (u : Plane) (F : Plane → ℝ) (p : Plane) := fderiv ℝ F p u

def jet (F : Plane → ℝ) (p u v w : Plane) := D u (D v (D w F)) p

end PairSums
