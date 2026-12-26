module

public import PairSums.TieAverage
public import PairSums.TieSymmetry

@[expose] public section
/-! The global obstruction for pair sums on the shape torus of three circle particles. -/
noncomputable section

namespace PairSums.Tie
open Set Real

variable {E m₁ m₂ m₃ : ℝ} {f g h : ℝ → ℝ} (hf : Profile f) (hg : Profile g)
  (hh : Profile h) (hp : Positive E f g h)

include hf hg hh hp in
/-- The two terms in the second derivative of the integral of the logarithmic factor.
No assumption of a strict force at every interior point is necessary. -/
theorem average_formula :
    deriv (deriv (periodIntegral (logFactor E f g h))) π =
      deriv (deriv f) π * (∫ v in (0:ℝ)..2*π, 1 / factor E f g h π v) +
      (∫ v in (0:ℝ)..2*π, deriv g v * deriv h (v-π) / factor E f g h π v ^ 2) := by
  have hc : Continuous (factor E f g h π) :=
    continuous_iff_continuousAt.mpr fun x => (factor_v hg hh E f π x).continuousAt
  have h₁ : Continuous (fun v => 1 / factor E f g h π v) :=
    continuous_const.div hc (fun v => (hp π v).ne')
  have h₂ : Continuous (fun v => deriv g v * deriv h (v-π) / factor E f g h π v ^ 2) :=
    (hg.c₁.mul (hh.c₁.comp (continuous_id.sub continuous_const))).div
      (hc.pow 2) (fun v => (sq_pos_of_pos (hp _ v)).ne')
  rw [average_identity hf hg hh hp, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((h₁.intervalIntegrable _ _).const_mul _) (h₂.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro v _
  have hn := (hp π v).ne'
  unfold remainder
  field_simp

include hf hg hh hp in
/-- For every pair the antipodal tie has points of positive curvature. All signs refer
to a single metric in the original coordinates. The three ties are `u = π`, `v = π`,
and `v - u = π`. In each case the third particle lies strictly between the tied particles. -/
theorem all_ties (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    (∃ v ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) π v < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h π v) ∧
    (∃ u ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) u π < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h u π) ∧
    (∃ s ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) (-s) (π-s) < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h (-s) (π-s)) := by
  refine ⟨positive_curvature hf hg hh hp h₁ h₂ m₃, ?_, ?_⟩
  · obtain ⟨u,hu,hl,hk⟩ :=
      positive_curvature hg hf hh (swap_positive hh hp) h₃ h₂ m₁
    exact ⟨u,hu,(swap_mass hf hg hh hp m₁ m₂ m₃ u π) ▸ hl,
      (swap_curvature hf hg hh hp m₁ m₂ m₃ u π) ▸ hk⟩
  · obtain ⟨s,hs,hl,hk⟩ :=
      positive_curvature hh hf hg (cycle_positive hf hg hp) h₃ h₁ m₂
    refine ⟨s,hs,?_⟩
    rw [← cycle_mass hf hg hh hp, ← cycle_curvature hf hg hh hp,
      neg_neg, show π-s-(-s) = π by ring]
    exact ⟨hl,hk⟩

include hf hg hh hp in
/-- Global pair-sum obstruction, with the full-period integral and the pointwise strict
signs for all three ties. The mass coefficients agree with those obtained by applying the
particle Laplacian directly to the translation-invariant lift. -/
theorem global_obstruction (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    (∀ x y z, particleLaplace m₁ m₂ m₃ (liftShape (logFactor E f g h)) x y z =
      massLaplacian m₁ m₂ m₃ (logFactor E f g h) (x-y) (z-y)) ∧
    deriv (deriv (periodIntegral (logFactor E f g h))) π < 0 ∧
    (∫ v in (0:ℝ)..2*π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) π v) < 0 ∧
    (∃ v ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) π v < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h π v) ∧
    (∃ u ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) u π < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h u π) ∧
    (∃ s ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) (-s) (π-s) < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h (-s) (π-s)) :=
  ⟨mass_from_particles hf hg hh hp m₁ m₂ m₃, average_negative hf hg hh hp,
    laplace_integral_negative hf hg hh hp (add_pos (inv_pos.mpr h₁) (inv_pos.mpr h₂))
      (2*m₂⁻¹) (m₂⁻¹ + m₃⁻¹), all_ties hf hg hh hp h₁ h₂ h₃⟩

end PairSums.Tie
