module

public import PairSums.JetResult
public import PairSums.JetSecond
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section
/-! Identification of the successive directional derivatives used in the obstruction
with evaluations of the multilinear differential. -/
noncomputable section
namespace PairSums
open scoped ContDiff

variable {F : Plane → ℝ} {a : ℝ} {f g h : ℝ → ℝ}

theorem cap_smooth (ha : 0 < a) (C : ℝ) : ContDiff ℝ ∞ (cap C a) := by
  have H : ∀ p : Plane, 1 + dot p p / a ≠ 0 := by
    intro p
    have H₀ : 0 ≤ dot p p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    positivity
  unfold cap
  apply ContDiff.exp
  apply ContDiff.add contDiff_const
  apply ContDiff.div contDiff_const _ H
  unfold dot
  fun_prop

theorem ridge_smooth (hf : ContDiff ℝ ∞ f) (u : Plane) : ContDiff ℝ ∞ (ridge u f) := by
  have hd : ContDiff ℝ ∞ (dot u) := by unfold dot; fun_prop
  exact hf.comp hd

theorem ridge_sum_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (u v w : Plane) : ContDiff ℝ ∞ (ridge u f + ridge v g + ridge w h) :=
  ((ridge_smooth hf u).add (ridge_smooth hg v)).add (ridge_smooth hh w)

private lemma D_apply (hf : ContDiff ℝ ∞ F) {n : ℕ} (p u : Plane) (m : Fin n → Plane) :
    D u (fun x => iteratedFDeriv ℝ n F x m) p =
      iteratedFDeriv ℝ (n+1) F p (Matrix.vecCons u m) := by
  have hn : (n : WithTop ℕ∞) < ∞ := by exact_mod_cast ENat.coe_lt_top n
  have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ n F) p :=
    hf.differentiable_iteratedFDeriv (m:=n) hn p
  rw [D,fderiv_continuousMultilinear_apply_const_apply hD,iteratedFDeriv_succ_apply_left,
    Matrix.cons_val_zero,Fin.tail_vecCons]

theorem second_eq (hf : ContDiff ℝ ∞ F) (p v w : Plane) :
    D v (D w F) p = iteratedFDeriv ℝ 2 F p ![v,w] := by
  have he : D w F = fun x => iteratedFDeriv ℝ 1 F x ![w] := by
    funext x
    rw [iteratedFDeriv_one_apply]
    rfl
  rw [he]
  exact D_apply hf p v ![w]

theorem jet_eq (hf : ContDiff ℝ ∞ F) (p u v w : Plane) :
    jet F p u v w = iteratedFDeriv ℝ 3 F p ![u,v,w] := by
  have he : D v (D w F) = fun x => iteratedFDeriv ℝ 2 F x ![v,w] :=
    funext fun x => second_eq hf x v w
  rw [jet,he]
  exact D_apply hf p u ![v,w]

end PairSums

