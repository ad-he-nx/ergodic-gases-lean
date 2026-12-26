module

public import Gases.Models

public import PairSums.TieObstruction

@[expose] public section
/-! Derivation of the shape-space mass Laplacian directly from particle coordinates. -/
noncomputable section

namespace PairSums.Tie
open Real

/- Pull a function of the differences back to the full three-position space. -/

/- The ordinary inverse-mass weighted sum of pure second derivatives in particle coordinates. -/

variable {E : ℝ} {f g h : ℝ → ℝ} (hf : Profile f) (hg : Profile g) (hh : Profile h)
  (hp : Positive E f g h)

include hf hg in
theorem factor_middle (E : ℝ) (h : ℝ → ℝ) (x y z : ℝ) :
    HasDerivAt (fun s => liftShape (factor E f g h) x s z)
      (-deriv f (x-y) - deriv g (z-y)) y := by
  have dh := (hf.d (x-y)).comp y ((hasDerivAt_id' y).const_sub x)
  have dg := (hg.d (z-y)).comp y ((hasDerivAt_id' y).const_sub z)
  simpa only [liftShape, factor, sub_sub_sub_cancel_right, Function.comp_def,
      mul_neg_one, Pi.add_def, ← sub_eq_add_neg] using
    (((dh.const_add E).add dg).add_const (h (z-x)))

include hf hg hp in
theorem log_middle (x y z : ℝ) :
    deriv (fun s => liftShape (logFactor E f g h) x s z) y =
      (-deriv f (x-y) - deriv g (z-y)) / factor E f g h (x-y) (z-y) :=
  ((factor_middle hf hg E h x y z).log (hp _ _).ne').deriv

include hf hg hp in
theorem log_middle_twice (x y z : ℝ) :
    deriv (deriv (fun s => liftShape (logFactor E f g h) x s z)) y =
      ((deriv (deriv f) (x-y) + deriv (deriv g) (z-y)) * factor E f g h (x-y) (z-y) -
        (deriv f (x-y) + deriv g (z-y)) ^ 2) / factor E f g h (x-y) (z-y) ^ 2 := by
  have df := (hf.dd (x-y)).comp y ((hasDerivAt_id' y).const_sub x)
  have dg := (hg.dd (z-y)).comp y ((hasDerivAt_id' y).const_sub z)
  have dn := df.neg.sub dg
  have eq := (dn.div (factor_middle hf hg E h x y z) (hp _ _).ne').deriv
  rw [show deriv (fun s => liftShape (logFactor E f g h) x s z) =
      fun s => (-deriv f (x-s) - deriv g (z-s)) / factor E f g h (x-s) (z-s)
    from funext fun s => log_middle hf hg hp x s z]
  simp only [Function.comp_def, Pi.div_def, Pi.neg_def, Pi.sub_def, mul_neg_one, neg_neg,
    sub_neg_eq_add, liftShape] at eq
  rw [eq]
  ring

theorem left_twice (F : ℝ → ℝ → ℝ) (x y z : ℝ) :
    deriv (deriv (fun s => liftShape F s y z)) x =
      du (du F) (x-y) (z-y) := by
  unfold liftShape
  rw [show deriv (fun s => F (s-y) (z-y)) = fun s => du F (s-y) (z-y) from
    funext fun s => deriv_comp_sub_const (fun t => F t (z-y)) y s]
  exact deriv_comp_sub_const (fun t => du F t (z-y)) y x

theorem right_twice (F : ℝ → ℝ → ℝ) (x y z : ℝ) :
    deriv (deriv (fun s => liftShape F x y s)) z =
      dv (dv F) (x-y) (z-y) := by
  unfold liftShape
  rw [show deriv (fun s => F (x-y) (s-y)) = fun s => dv F (x-y) (s-y) from
    funext fun s => deriv_comp_sub_const (F (x-y)) y s]
  exact deriv_comp_sub_const (dv F (x-y)) y z

include hf hg hh hp in
/-- The constant-coefficient operator on the shape torus agrees with direct differentiation
of the translation-invariant logarithmic factor in the three unconstrained coordinates. -/
theorem mass_from_particles (m₁ m₂ m₃ x y z : ℝ) :
    particleLaplace m₁ m₂ m₃ (liftShape (logFactor E f g h)) x y z =
    massLaplacian m₁ m₂ m₃ (logFactor E f g h) (x-y) (z-y) := by
  have huv : dv (du (logFactor E f g h)) (x-y) (z-y) = _ :=
    (log_uv hf hg hh hp (x-y) (z-y)).deriv
  have hvv : dv (dv (logFactor E f g h)) (x-y) (z-y) = _ :=
    (log_vv hg hh hp (x-y) (z-y)).deriv
  rw [particleLaplace, left_twice, right_twice, log_middle_twice hf hg hp,
    massLaplacian, laplace, log_uu hf hh hp, huv, hvv]
  ring

end PairSums.Tie
