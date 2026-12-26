module

public import Gases.Models

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Signs of derivatives of repulsive summands in a Jacobi factor on the circle. -/
noncomputable section

namespace PairSums.Tie
open Set Real Filter Topology

/- Only strict increase of values is needed. Derivatives may vanish at interior points. -/

namespace Profile
variable {f g h : ℝ → ℝ}

/-- The stronger strict force assumption is sufficient as well. -/
theorem of_deriv_pos (hc : ContDiff ℝ 2 f) (he : ∀ x, f (-x) = f x)
    (hp : Function.Periodic f (2 * π)) (hd : ∀ x ∈ Ioo 0 π, 0 < deriv f x) :
    Profile f :=
  ⟨hc, he, hp, strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc.continuous.continuousOn
    (fun x hx => hd x (interior_subset hx))⟩

theorem d (hf : Profile f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (hf.smooth.differentiable (by decide) x).hasDerivAt

theorem dd (hf : Profile f) (x : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  (hf.smooth.differentiable_deriv_two x).hasDerivAt

theorem odd (hf : Profile f) (x : ℝ) : deriv f (-x) = -deriv f x := by
  have eq := deriv_comp_neg f x
  rw [show (fun y => f (-y)) = f from funext hf.even] at eq
  linarith

theorem zero (hf : Profile f) : deriv f 0 = 0 := by
  have eq := hf.odd 0
  rw [neg_zero] at eq
  linarith

theorem tie (hf : Profile f) : deriv f π = 0 := by
  have eq := deriv_comp_add_const f (2 * π) (-π)
  rw [show (fun x => f (x + 2 * π)) = f from funext hf.periodic,
    show -π + 2 * π = π by ring, hf.odd] at eq
  linarith

theorem nonneg (hf : Profile f) {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 ≤ deriv f x := by
  rw [← derivWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2)]
  exact hf.increasing.monotoneOn.derivWithin_nonneg

theorem second_nonpos (hf : Profile f) : deriv (deriv f) π ≤ 0 := by
  by_contra! hpos
  have hc : Continuous (deriv (deriv f)) :=
    (hf.smooth.deriv' (n := 1)).continuous_deriv_one
  obtain ⟨l,r,hπ,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos))
  obtain ⟨x,hx,hxπ⟩ := exists_between (max_lt pi_pos hπ.1)
  have hm : StrictMonoOn (deriv f) (Ioo l r) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      hf.smooth.differentiable_deriv_two.continuous.continuousOn
      (fun _ hz => hs (interior_subset hz))
  have hsx := hm ⟨(max_lt_iff.mp hx).2,hxπ.trans hπ.2⟩ hπ hxπ
  rw [hf.tie] at hsx
  exact hsx.not_ge (hf.nonneg ⟨(max_lt_iff.mp hx).1,hxπ⟩)

theorem somewhere (hf : Profile f) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π) :
    ∃ x ∈ Ioo a b, 0 < deriv f x := by
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope f hab hf.smooth.continuous.continuousOn
    (hf.smooth.differentiable (by decide)).differentiableOn
  refine ⟨x,hx,?_⟩
  rw [he]
  exact div_pos (sub_pos.mpr (hf.increasing ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab))
    (sub_pos.mpr hab)

/-- Even when derivatives have large zero sets, strict increase forces overlap. -/
theorem overlap (hg : Profile g) (hh : Profile h) :
    ∃ v ∈ Ioo 0 π, 0 < deriv g v ∧ deriv h (v - π) < 0 := by
  obtain ⟨x,hx,hg'⟩ := hg.somewhere (a := π/3) (b := 2*π/3)
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos])
  have hx0 : 0 < x := by linarith [pi_pos,hx.1]
  have hxπ : x < π := by linarith [pi_pos,hx.2]
  have hc := hg.smooth.differentiable_deriv_two.continuous
  obtain ⟨l,r,hlr,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hg'))
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hlr.2 hxπ)
  obtain ⟨u,hu,hu'⟩ := hh.somewhere (a := π-b) (b := π-x)
    (by linarith [(lt_min_iff.mp hb').2]) (by linarith) (by linarith)
  refine ⟨π-u,⟨by linarith [hu.2],by linarith [hu.1,(lt_min_iff.mp hb').2]⟩,
    hs ⟨by linarith [hlr.1,hu.2],by linarith [hu.1,(lt_min_iff.mp hb').1]⟩,?_⟩
  rw [show π-u-π = -u by ring, hh.odd]
  exact neg_neg_of_pos hu'

end Profile
end PairSums.Tie
