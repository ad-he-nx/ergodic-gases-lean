module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.NormNum

@[expose] public section
/-! Smooth dependence of fixed points of a uniformly contracting family
on a planar parameter. The graph map and every differential of it are
bijective by contraction on the second variable. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open Set Filter Metric
open scoped NNReal Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace Implicit
abbrev P := ℝ × ℝ

def graph (G : P × E → E) (x : P × E) := (x.1,x.2 - G x)

omit [NormedSpace ℝ E] in
theorem bijective {G : P × E → E}
    (hc : ∀ p : P, LipschitzWith (1/2) (fun u => G (p,u))) :
    Function.Bijective (graph G) := by
  have H (p : P) (v : E) : ContractingWith (1/2) (fun u => v + G (p,u)) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_add_left]
    exact (hc p).dist_le_mul x y
  constructor
  · rintro ⟨p,u⟩ ⟨q,v⟩ h
    change (p,u-G (p,u)) = (q,v-G (q,v)) at h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    have B := H p (u-G (p,u))
    exact Prod.ext rfl ((B.fixedPoint_unique (x:=u) (sub_add_cancel _ _)).trans
      (B.fixedPoint_unique (x:=v) (by change u-G (p,u)+G (p,v) = v; rw [e,sub_add_cancel])).symm)
  · rintro ⟨p,v⟩
    let B := H p v
    let w := ContractingWith.fixedPoint _ B
    have e : v+G (p,w) = w := B.fixedPoint_isFixedPt
    exact ⟨(p,w),Prod.ext rfl (sub_eq_iff_eq_add.mpr e.symm)⟩

theorem differential {G : P × E → E} (hg : ContDiff ℝ ∞ G)
    (hc : ∀ p : P, LipschitzWith (1/2) (fun u => G (p,u))) (x : P × E) :
    ∃ A : (P × E) ≃L[ℝ] (P × E), HasFDerivAt (graph G) A.toContinuousLinearMap x := by
  let D := fderiv ℝ G x
  let B := D.comp (ContinuousLinearMap.inr ℝ P E)
  have h : HasFDerivAt G D x := (hg.differentiable (by simp) x).hasFDerivAt
  have b : HasFDerivAt (fun v => G (x.1,v)) B x.2 :=
    h.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)
  have size : ‖B‖ ≤ ((1/2 : ℝ≥0):ℝ) := by
    rw [←b.fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ (hc x.1)
  have lip (p : P) : LipschitzWith (1/2) (fun v => D (p,v)) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have t : D (p,u) - D (p,v) = B (u-v) := by
      rw [←map_sub]
      change D (p-p,u-v) = D (0,u-v)
      rw [sub_self]
    rw [dist_eq_norm,t,dist_eq_norm]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right size (norm_nonneg _))
  let L : P × E →L[ℝ] P × E := (ContinuousLinearMap.fst ℝ P E).prod
    (ContinuousLinearMap.snd ℝ P E - D)
  have d : HasFDerivAt (graph G) L x := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub h)
  have i : Function.Bijective L := bijective (G:=D) lip
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr i.1)
    (LinearMap.range_eq_top.mpr i.2),d⟩

end Implicit

open Implicit in
theorem smooth_fixed (G : (ℝ × ℝ) × E → E) (hg : ContDiff ℝ ∞ G)
    (hc : ∀ p : ℝ × ℝ, LipschitzWith (1/2) (fun u => G (p,u)))
    (z : ℝ × ℝ → E) (hz : ∀ p, G (p,z p) = z p) : ContDiff ℝ ∞ z := by
  have S : ContDiff ℝ ∞ (graph G) :=
    contDiff_fst.prodMk (contDiff_snd.sub hg)
  choose A d using differential hg hc
  have O : IsOpenMap (graph G) :=
    isOpenMap_of_hasStrictFDerivAt_equiv (f':=A)
      (fun x => S.contDiffAt.hasStrictFDerivAt' (d x) (by simp))
  let H := (Equiv.ofBijective (graph G) (bijective hc)).toHomeomorphOfContinuousOpen
    S.continuous O
  have g : ContDiff ℝ ∞ H.symm := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    exact H.toOpenPartialHomeomorph.contDiffAt_symm (a:=y) (f₀':=A (H.symm y))
      (mem_univ _) (d (H.symm y)) S.contDiffAt
  have e : z = fun p => (H.symm (p,0)).2 := by
    funext p
    have eq : H (p,z p) = (p,0) := by
      change (p,z p-G (p,z p)) = (p,0)
      rw [hz,sub_self]
    rw [←eq,Homeomorph.symm_apply_apply]
  rw [e]
  exact (g.comp (contDiff_id.prodMk contDiff_const)).snd

end Gases.RingGas.Maxwell
