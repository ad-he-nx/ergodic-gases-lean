module

public import PairSums.TieMass

@[expose] public section
/-! Relabeling particles transports the *same* curvature to all three classes of ties. -/
noncomputable section
namespace PairSums.Tie
open Real Set

variable {E : ℝ} {f g h : ℝ → ℝ} (hf : Profile f) (hg : Profile g) (hh : Profile h)
  (hp : Positive E f g h)

include hh in
theorem swap_factor (E : ℝ) (f g : ℝ → ℝ) (u v : ℝ) :
    factor E g f h v u = factor E f g h u v := by
  unfold factor
  rw [← neg_sub v u, hh.even]
  ring

include hf hg in
theorem cycle_factor (E : ℝ) (h : ℝ → ℝ) (u v : ℝ) :
    factor E h f g (v-u) (-u) = factor E f g h u v := by
  unfold factor
  rw [show -u - (v-u) = -v by ring, hf.even, hg.even]
  ring

include hh hp in
theorem swap_positive : Positive E g f h := by
  intro u v
  rw [swap_factor hh]
  exact hp _ _

include hf hg hp in
theorem cycle_positive : Positive E h f g := by
  intro u v
  convert! hp (-v) (u-v) using 1
  simpa only [sub_neg_eq_add, sub_add_cancel, neg_neg] using
    cycle_factor hf hg E h (-v) (u-v)

include hf hg hh hp in
theorem swap_mass (m₁ m₂ m₃ u v : ℝ) :
    massLaplacian m₃ m₂ m₁ (logFactor E g f h) v u =
      massLaplacian m₁ m₂ m₃ (logFactor E f g h) u v := by
  have he : liftShape (logFactor E g f h) =
      fun x y z => liftShape (logFactor E f g h) z y x := by
    funext x y z
    exact congrArg log (swap_factor hh E f g _ _)
  have he₁ := mass_from_particles hg hf hh (swap_positive hh hp) m₃ m₂ m₁ v 0 u
  have he₂ := mass_from_particles hf hg hh hp m₁ m₂ m₃ u 0 v
  simp only [sub_zero] at he₁ he₂
  rw [← he₁, ← he₂, he, particleLaplace, particleLaplace]
  ring

include hf hg hh hp in
theorem cycle_mass (m₁ m₂ m₃ u v : ℝ) :
    massLaplacian m₃ m₁ m₂ (logFactor E h f g) (v-u) (-u) =
      massLaplacian m₁ m₂ m₃ (logFactor E f g h) u v := by
  have he : liftShape (logFactor E h f g) =
      fun x y z => liftShape (logFactor E f g h) y z x := by
    funext x y z
    unfold liftShape logFactor
    apply congrArg log
    simpa only [sub_sub_sub_cancel_right, neg_sub] using! cycle_factor hf hg E h (y-z) (x-z)
  have he₁ := mass_from_particles hh hf hg (cycle_positive hf hg hp) m₃ m₁ m₂ v u 0
  have he₂ := mass_from_particles hf hg hh hp m₁ m₂ m₃ u 0 v
  simp only [sub_zero, zero_sub] at he₁ he₂
  rw [← he₁, ← he₂, he, particleLaplace, particleLaplace]
  ring

include hf hg hh hp in
theorem swap_curvature (m₁ m₂ m₃ u v : ℝ) :
    curvature m₃ m₂ m₁ E g f h v u = curvature m₁ m₂ m₃ E f g h u v := by
  rw [curvature, curvature, swap_factor hh, swap_mass hf hg hh hp]

include hf hg hh hp in
theorem cycle_curvature (m₁ m₂ m₃ u v : ℝ) :
    curvature m₃ m₁ m₂ E h f g (v-u) (-u) = curvature m₁ m₂ m₃ E f g h u v := by
  rw [curvature, curvature, cycle_factor hf hg, cycle_mass hf hg hh hp]

end PairSums.Tie
