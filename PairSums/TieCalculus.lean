module

public import Gases.Models

public import PairSums.TieProfiles
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! The partials in shape coordinates and the one-dimensional divergence identity. -/
noncomputable section

namespace PairSums.Tie
open Real

/- The Jacobi factor uses shape coordinates `u = q₁ - q₂`, `v = q₃ - q₂`. -/

/- Constant coefficient Laplacian. The mixed coefficient includes the factor two. -/

/- Boundary flux chosen to leave a signed remainder in the Laplacian along `u = π`. -/

variable {E : ℝ} {f g h : ℝ → ℝ}

/- The Jacobi factor is strictly positive on the whole shape torus. -/

section
variable (hf : Profile f) (hg : Profile g) (hh : Profile h) (hp : Positive E f g h)
include hf hh in
theorem factor_u (E : ℝ) (g : ℝ → ℝ) (u v : ℝ) :
    HasDerivAt (fun s => factor E f g h s v) (deriv f u - deriv h (v-u)) u := by
  have dh := (hh.d (v-u)).comp u ((hasDerivAt_id' u).const_sub v)
  simpa only [factor, Function.comp_def, mul_neg_one, sub_eq_add_neg] using!
    ((((hf.d u).const_add E).add_const (g v)).add dh)

include hg hh in
theorem factor_v (E : ℝ) (f : ℝ → ℝ) (u v : ℝ) :
    HasDerivAt (factor E f g h u) (deriv g v + deriv h (v-u)) v := by
  have dh := (hh.d (v-u)).comp v ((hasDerivAt_id' v).sub_const u)
  simpa only [factor, Function.comp_def, mul_one] using!
    (((hg.d v).const_add (E+f u)).add dh)

include hf hh hp in
theorem log_u (u v : ℝ) :
    du (logFactor E f g h) u v = (deriv f u - deriv h (v-u)) / factor E f g h u v :=
  ((factor_u hf hh E g u v).log (hp u v).ne').deriv

include hg hh hp in
theorem log_v (u v : ℝ) :
    dv (logFactor E f g h) u v = (deriv g v + deriv h (v-u)) / factor E f g h u v :=
  ((factor_v hg hh E f u v).log (hp u v).ne').deriv

include hf hh hp in
theorem log_uu (u v : ℝ) :
    du (du (logFactor E f g h)) u v =
    ((deriv (deriv f) u + deriv (deriv h) (v-u)) * factor E f g h u v -
      (deriv f u - deriv h (v-u)) ^ 2) / factor E f g h u v ^ 2 := by
  have dh := (hh.dd (v-u)).comp u ((hasDerivAt_id' u).const_sub v)
  have dn := (hf.dd u).sub dh
  have eq := (dn.div (factor_u hf hh E g u v) (hp u v).ne').deriv
  unfold du
  simp_rw [show (fun s => deriv (fun x => logFactor E f g h x v) s) =
      fun s => (deriv f s - deriv h (v-s)) / factor E f g h s v from
    funext fun s => log_u hf hh hp s v]
  simpa only [Function.comp_def, Pi.div_def, Pi.sub_def, mul_neg_one, sub_neg_eq_add, pow_two]
    using eq

include hf hg hh hp in
theorem log_uv (u v : ℝ) :
    HasDerivAt (du (logFactor E f g h) u)
      ((-deriv (deriv h) (v-u) * factor E f g h u v -
        (deriv f u - deriv h (v-u)) * (deriv g v + deriv h (v-u))) /
        factor E f g h u v ^ 2) v := by
  have dh := (hh.dd (v-u)).comp v ((hasDerivAt_id' v).sub_const u)
  have dn := dh.const_sub (deriv f u)
  rw [show du (logFactor E f g h) u =
      fun s => (deriv f u - deriv h (s-u)) / factor E f g h u s from
    funext fun s => log_u hf hh hp u s]
  simpa only [Function.comp_def, Pi.div_def, mul_one] using!
    dn.div (factor_v hg hh E f u v) (hp u v).ne'

include hg hh hp in
theorem log_vv (u v : ℝ) :
    HasDerivAt (dv (logFactor E f g h) u)
      (((deriv (deriv g) v + deriv (deriv h) (v-u)) * factor E f g h u v -
        (deriv g v + deriv h (v-u)) ^ 2) / factor E f g h u v ^ 2) v := by
  have dh := (hh.dd (v-u)).comp v ((hasDerivAt_id' v).sub_const u)
  have dn := (hg.dd v).add dh
  rw [show dv (logFactor E f g h) u =
      fun s => (deriv g s + deriv h (s-u)) / factor E f g h u s from
    funext fun s => log_v hg hh hp u s]
  simpa only [Function.comp_def, Pi.div_def, Pi.add_def, mul_one, pow_two] using!
    dn.div (factor_v hg hh E f u v) (hp u v).ne'

include hf hg hh hp in
theorem flux_deriv (a b c v : ℝ) :
    HasDerivAt (flux a b c (logFactor E f g h))
      ((b-a) * dv (du (logFactor E f g h)) π v + c * dv (dv (logFactor E f g h)) π v) v :=
  ((((log_uv hf hg hh hp π v).differentiableAt.hasDerivAt).const_mul (b-a)).add
    (((log_vv hg hh hp π v).differentiableAt.hasDerivAt).const_mul c))

include hf hg hh hp in
theorem flux_zero (a b c : ℝ) : flux a b c (logFactor E f g h) 0 = 0 := by
  simp [flux, log_u hf hh hp, log_v hg hh hp, hf.tie, hg.zero, hh.odd, hh.tie]

include hf hg hh hp in
theorem flux_tie (a b c : ℝ) : flux a b c (logFactor E f g h) π = 0 := by
  simp [flux, log_u hf hh hp, log_v hg hh hp, hf.tie, hg.tie, hh.zero]

include hf hg hh hp in
/-- Pointwise version of integration by parts on the tie. -/
theorem flux_identity (a b c v : ℝ) :
    laplace a b c (logFactor E f g h) π v =
      deriv (flux a b c (logFactor E f g h)) v +
      a * ((deriv (deriv f) π * factor E f g h π v + deriv g v * deriv h (v-π)) /
        factor E f g h π v ^ 2) := by
  have huv : dv (du (logFactor E f g h)) π v = _ := (log_uv hf hg hh hp π v).deriv
  rw [laplace, (flux_deriv hf hg hh hp a b c v).deriv, log_uu hf hh hp π v, huv, hf.tie]
  ring

end
end PairSums.Tie
