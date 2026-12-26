module

public import Gases.AnalyticGeometry
public import Gases.Hessian

@[expose] public section
/-! A radial momentum that works with perturbed conformal factors. Using the
*actual* density in the momentum cancels all velocity-dependent error terms. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface
open Cap (Path)
set_option maxHeartbeats 600000
variable {F : Scalar} {p : Point} {q : Path} {t : ℝ} {j : Index}

def locPath (q : Path) (t : ℝ) : Point := (q.x t,q.y t)
def radialDot (j : Index) (q : Path) (t : ℝ) :=
  (q.x t - cx j)*q.u t + (q.y t - cy j)*q.v t
def momentum (F : Scalar) (j : Index) (q : Path) (t : ℝ) :=
  exp (2*F (q.x t) (q.y t))*radialDot j q t
def drift (F : Scalar) (j : Index) (p : Point) :=
  1 + gradX F p.1 p.2 * (p.1-cx j) + gradY F p.1 p.2 * (p.2-cy j)

lemma radialDot_deriv (g : Geodesic F q t) (j : Index) :
    HasDerivAt (radialDot j q)
      (q.w t * drift F j (locPath q t) - 2*along F q t * radialDot j q t) t := by
  convert! ((g.dx.sub_const (cx j)).fun_mul g.du).add
    ((g.dy.sub_const (cy j)).fun_mul g.dv) using 1
  unfold radialDot drift locPath Cap.Path.w; dsimp; ring

lemma momentum_deriv (hf : Smooth₂ F) (g : Geodesic F q t) (j : Index) :
    HasDerivAt (momentum F j q) (drift F j (locPath q t)) t := by
  have H := (((chain_xy hf g.dx g.dy).const_mul 2).exp).fun_mul (radialDot_deriv g j)
  convert! H using 1
  linear_combination -drift F j (locPath q t) * g.speed

lemma radial_deriv (g : Geodesic F q t) (j : Index) (a : ℝ) :
    HasDerivAt (fun z => r j (locPath q z)/a)
      (2 * exp (-2*F (q.x t) (q.y t)) * momentum F j q t/a) t := by
  convert! ((((g.dx.sub_const (cx j)).fun_pow 2).add
    ((g.dy.sub_const (cy j)).fun_pow 2)).div_const a) using 1
  rw [momentum,neg_mul,exp_neg]
  have hp := exp_pos (2*F (q.x t) (q.y t))
  rw [show 2 * (exp (2*F (q.x t) (q.y t)))⁻¹ *
    (exp (2*F (q.x t) (q.y t)) * radialDot j q t) =
    2 * radialDot j q t by field_simp]
  norm_num [radialDot]; ring

end Gases.Approx.Grid

