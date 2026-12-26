module

public import Gases.Models

public import PairSums.TieCalculus

@[expose] public section
/-! A strictly negative mass Laplacian somewhere along each tie. -/
noncomputable section

namespace PairSums.Tie
open Set Real Filter Topology

/-- A differentiable flux with equal endpoints and nonnegative derivative on the
interior cannot have a positive derivative at even one interior point. -/
theorem flat_of_nonneg {F : ℝ → ℝ} (hd : Differentiable ℝ F) (he : F 0 = F π)
    (hn : ∀ x ∈ Ioo 0 π, 0 ≤ deriv F x) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    deriv F x = 0 := by
  have hm : MonotoneOn F (Icc 0 π) := monotoneOn_of_deriv_nonneg
    (convex_Icc 0 π) hd.continuous.continuousOn hd.differentiableOn
    (by rw [interior_Icc]; exact hn)
  have hc : F =ᶠ[𝓝 x] fun _ => F 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    have hz' := Ioo_subset_Icc_self hz
    exact le_antisymm ((hm hz' (right_mem_Icc.mpr pi_pos.le) hz.2.le).trans_eq he.symm)
      (hm (left_mem_Icc.mpr pi_pos.le) hz' hz.1.le)
  exact (hc.deriv_eq).trans (deriv_const _ _)

/-- The coefficient of the pure normal derivative is the only one whose sign matters. -/
theorem laplace_negative {E a : ℝ} {f g h : ℝ → ℝ}
    (hf : Profile f) (hg : Profile g) (hh : Profile h) (hp : Positive E f g h)
    (ha : 0 < a) (b c : ℝ) :
    ∃ v ∈ Ioo 0 π, laplace a b c (logFactor E f g h) π v < 0 := by
  let F := flux a b c (logFactor E f g h)
  have hd : Differentiable ℝ F := fun x => (flux_deriv hf hg hh hp a b c x).differentiableAt
  have he : F 0 = F π := (flux_zero hf hg hh hp a b c).trans (flux_tie hf hg hh hp a b c).symm
  by_contra! hcontra
  have hn : ∀ x ∈ Ioo 0 π, 0 ≤ deriv F x := by
    intro x hx
    have hx' := hcontra x hx
    rw [flux_identity hf hg hh hp] at hx'
    have hhx : deriv h (x-π) ≤ (0:ℝ) := by
      rw [show x-π = -(π-x) by ring, hh.odd]
      exact neg_nonpos.mpr (hh.nonneg ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩)
    exact le_trans hx' (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos ha.le
        (div_nonpos_of_nonpos_of_nonneg (add_nonpos
          (mul_nonpos_of_nonpos_of_nonneg hf.second_nonpos (hp π x).le)
          (mul_nonpos_of_nonneg_of_nonpos (hg.nonneg hx) hhx)) (sq_nonneg _))))
  obtain ⟨x,hx,hgx,hhx⟩ := hg.overlap hh
  have hz := flat_of_nonneg hd he hn hx
  have hx' := hcontra x hx
  unfold F at hz
  rw [flux_identity hf hg hh hp, hz, zero_add] at hx'
  exact hx'.not_gt (mul_neg_of_pos_of_neg ha
    (div_neg_of_neg_of_pos (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonpos_of_nonneg hf.second_nonpos (hp π x).le)
      (mul_neg_of_pos_of_neg hgx hhx)) (sq_pos_of_pos (hp π x))))

/- In shape coordinates the inverse mass form has diagonal entries
`m₁⁻¹ + m₂⁻¹`, `m₂⁻¹ + m₃⁻¹` and off-diagonal entry `m₂⁻¹`. -/

/- Gaussian curvature in the flat mass coordinates, by the conformal formula
for `factor E f g h` times the flat mass metric. -/

/-- Positive curvature occurs away from the endpoints of the half tie. -/
theorem positive_curvature {E m₁ m₂ : ℝ} {f g h : ℝ → ℝ}
    (hf : Profile f) (hg : Profile g) (hh : Profile h) (hp : Positive E f g h)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (m₃ : ℝ) :
    ∃ v ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) π v < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h π v := by
  obtain ⟨v,hv,hl⟩ := laplace_negative hf hg hh hp
    (add_pos (inv_pos.mpr h₁) (inv_pos.mpr h₂)) (2*m₂⁻¹) (m₂⁻¹ + m₃⁻¹)
  exact ⟨v,hv,hl,div_pos (neg_pos.mpr hl) (mul_pos two_pos (hp _ _))⟩

end PairSums.Tie
