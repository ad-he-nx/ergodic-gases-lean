module

public import PairSums.JetBase

@[expose] public section
noncomputable section
namespace PairSums
open scoped ContDiff
variable {u v w p q : Plane} {F G : Plane → ℝ} {a b C : ℝ}


/-- A differentiability certificate retaining only one value of the differential. -/
structure DX (u p : Plane) (F : Plane → ℝ) (a : ℝ) : Prop where
  diff : DifferentiableAt ℝ F p
  value : D u F p = a

namespace DX

lemma change_val (h : DX u p F a) (e : a = b) : DX u p F b := e ▸ h

lemma add (f : DX u p F a) (g : DX u p G b) :
    DX u p (fun x => F x + G x) (a+b) := by
  refine ⟨f.diff.add g.diff,?_⟩
  change fderiv ℝ (F+G) p u = _
  rw [fderiv_add f.diff g.diff,ContinuousLinearMap.add_apply]
  exact congrArg₂ (·+·) f.value g.value

lemma mul (f : DX u p F a) (g : DX u p G b) :
    DX u p (fun x => F x * G x) (a*G p + F p*b) := by
  refine ⟨f.diff.mul g.diff,?_⟩
  change fderiv ℝ (F*G) p u = _
  rw [fderiv_mul f.diff g.diff,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  change F p * D u G p + G p * D u F p = _
  rw [f.value,g.value]
  ring

lemma const (u p : Plane) (c : ℝ) : DX u p (fun _ => c) 0 :=
  ⟨differentiableAt_const _,by change fderiv ℝ (Function.const Plane c) p u = 0; rw [fderiv_const];rfl⟩

lemma mul_const (f : DX u p F a) (c : ℝ) : DX u p (fun x => F x * c) (a*c) :=
  (f.mul (const u p c)).change_val (by simp)

lemma comp {g : ℝ → ℝ} (f : DX u p F a) (hg : HasDerivAt g b (F p)) :
    DX u p (fun x => g (F x)) (b*a) := by
  have H := hg.comp_hasFDerivAt p f.diff.hasFDerivAt
  refine ⟨H.differentiableAt,?_⟩
  change fderiv ℝ (g ∘ F) p u = _
  rw [H.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
  exact congrArg (b * ·) f.value

lemma first (u p : Plane) : DX u p Prod.fst u.1 :=
  ⟨differentiableAt_fst,by unfold D;rw [fderiv_fst];rfl⟩

lemma second (u p : Plane) : DX u p Prod.snd u.2 :=
  ⟨differentiableAt_snd,by unfold D;rw [fderiv_snd];rfl⟩

lemma linear (u p v : Plane) : DX u p (dot v) (dot v u) := by
  let hx := (const u p v.1).mul (first u p)
  let hy := (const u p v.2).mul (second u p)
  exact (hx.add hy).change_val (by simp [dot])

lemma square (u p : Plane) : DX u p (fun x => dot x x) (2 * dot u p) := by
  let hx := (first u p).mul (first u p)
  let hy := (second u p).mul (second u p)
  exact (hx.add hy).change_val (by unfold dot; ring)
end DX

end PairSums

