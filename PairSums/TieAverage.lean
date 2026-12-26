module

public import Gases.Models

public import PairSums.TieIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
/-! Twice differentiating the average of the logarithmic Jacobi factor. -/
noncomputable section

namespace PairSums.Tie
open Set Real Filter Topology MeasureTheory

/- Integrate on a fixed period in the second coordinate. -/

/-- Differentiation under the integral sign via a compact rectangle about each parameter. -/
theorem periodIntegral_deriv {F D : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry F)) (hc' : Continuous (Function.uncurry D))
    (hd : ∀ u v, HasDerivAt (fun s => F s v) (D u v) u) :
    deriv (periodIntegral F) = periodIntegral D := by
  funext u
  let S := Icc (u-1) (u+1)
  have hs : S ∈ 𝓝 u := Icc_mem_nhds (by linarith) (by linarith)
  have hi : 0 ≤ 2*π := (mul_pos two_pos pi_pos).le
  have hc₁ : ∀ u, Continuous (F u) := fun x => hc.comp (continuous_const.prodMk continuous_id)
  have hc₂ : Continuous (D u) := hc'.comp (continuous_const.prodMk continuous_id)
  have hb : IsCompact (S ×ˢ Icc (0:ℝ) (2*π)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hb.exists_bound_of_continuousOn hc'.continuousOn
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*π))
  have hi₀ : Integrable (F u) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hi).mp ((hc₁ u).intervalIntegrable _ _)
  have hiB : Integrable (fun _ => B) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hi).mp (continuous_const.intervalIntegrable _ _)
  have hbound : ∀ᵐ v ∂μ, ∀ x ∈ S, ‖D x v‖ ≤ B := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := 2*π))]
      with v hv x hx
    exact hB (x,v) ⟨hx,Ioc_subset_Icc_self hv⟩
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := D) hs
    (Eventually.of_forall fun x => (hc₁ x).aestronglyMeasurable) hi₀
    hc₂.aestronglyMeasurable hbound hiB
    (Eventually.of_forall fun v x _ => hd x v)
  unfold periodIntegral
  simp_rw [intervalIntegral.integral_of_le hi]
  exact he.2.deriv

variable {E : ℝ} {f g h : ℝ → ℝ} (hf : Profile f) (hg : Profile g) (hh : Profile h)
  (hp : Positive E f g h)

include hf hg hh in
theorem factor_continuous (E : ℝ) : Continuous (Function.uncurry (factor E f g h)) := by
  have h₁ := hf.smooth.continuous
  have h₂ := hg.smooth.continuous
  have h₃ := hh.smooth.continuous
  unfold Function.uncurry factor
  fun_prop

include hf hg hh hp in
theorem log_u_continuous :
    Continuous (Function.uncurry (du (logFactor E f g h))) := by
  have h₁ := hf.c₁
  have h₂ := hh.c₁
  unfold Function.uncurry
  simp_rw [log_u hf hh hp]
  exact Continuous.div (by fun_prop) (factor_continuous hf hg hh E) (fun p => (hp p.1 p.2).ne')

include hf hg hh hp in
theorem log_uu_continuous :
    Continuous (Function.uncurry (du (du (logFactor E f g h)))) := by
  have h₁ := hf.c₁
  have h₂ := hh.c₁
  have h₃ := hf.c₂
  have h₄ := hh.c₂
  have hc := factor_continuous hf hg hh E
  unfold Function.uncurry at hc ⊢
  simp_rw [log_uu hf hh hp]
  exact Continuous.div (by fun_prop) (hc.pow 2) (fun p => (sq_pos_of_pos (hp p.1 p.2)).ne')

include hf hg hh hp in
theorem average_first : deriv (periodIntegral (logFactor E f g h)) =
    periodIntegral (du (logFactor E f g h)) := by
  refine periodIntegral_deriv ?_ (log_u_continuous hf hg hh hp) ?_
  · exact (factor_continuous hf hg hh E).log (fun p => (hp p.1 p.2).ne')
  · intro u v
    exact ((factor_u hf hh E g u v).log (hp u v).ne').differentiableAt.hasDerivAt

include hf hg hh hp in
theorem average_second : deriv (deriv (periodIntegral (logFactor E f g h))) =
    periodIntegral (du (du (logFactor E f g h))) := by
  rw [average_first hf hg hh hp]
  refine periodIntegral_deriv (log_u_continuous hf hg hh hp)
    (log_uu_continuous hf hg hh hp) ?_
  intro u v
  have dh := (hh.dd (v-u)).comp u ((hasDerivAt_id' u).const_sub v)
  have hd : DifferentiableAt ℝ (fun s => du (logFactor E f g h) s v) u := by
    simp_rw [log_u hf hh hp]
    exact (((hf.dd u).sub dh).div (factor_u hf hh E g u v) (hp u v).ne').differentiableAt
  exact hd.hasDerivAt

include hf hg hh hp in
theorem average_identity :
    deriv (deriv (periodIntegral (logFactor E f g h))) π =
    ∫ v in (0:ℝ)..2*π, remainder E f g h v := by
  have he := laplace_integral hf hg hh hp 1 0 0
  rw [average_second hf hg hh hp]
  simpa only [periodIntegral,laplace,zero_mul,one_mul,add_zero] using! he

include hf hg hh hp in
/-- The second derivative of the full-period logarithmic integral is strictly negative. -/
theorem average_negative :
    deriv (deriv (periodIntegral (logFactor E f g h))) π < 0 := by
  rw [average_identity hf hg hh hp]
  exact integral_remainder_negative hf hg hh hp

end PairSums.Tie
