module

public import Gases.AnalyticExtension
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
/-! Estimates and directional derivatives on the universal cover. The period
lattice here is the original square of side 2π. -/
noncomputable section
namespace Gases.Approx.Trig
open Real Set Filter Topology Pole Surface MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 600000
abbrev Func := Point → ℝ
abbrev Reg (F : Func) := ContDiff ℝ ∞ F
def box : Set Point := Icc (-π) π ×ˢ Icc (-π) π
def torus (F : Func) : Prop :=
  (∀ x y, F (x+2*π,y) = F (x,y)) ∧ ∀ x y, F (x,y+2*π) = F (x,y)

def dir (v : Point) (F : Func) (p : Point) := deriv (fun s : ℝ => F (p + s • v)) 0
def jet : List Point → Func → Func
  | [], F => F
  | v::l, F => jet l (dir v F)

variable {F G : Func} {E : Scalar}

lemma torus_symm (h : Symmetric E) : torus (fun p => E p.1 p.2) := by
  refine ⟨h.period,?_⟩
  intro x y
  show E x (y+2*π) = E x y
  rw [h.swap,h.period,h.swap]

lemma box_iff (p : Point) : p ∈ box ↔ ‖p‖ ≤ π := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
  rfl

lemma compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
lemma measurable : MeasurableSet box := compact.measurableSet

lemma int (hf : Continuous F) : IntegrableOn F box := hf.continuousOn.integrableOn_compact compact

lemma torus.reduce (h : torus F) (p : Point) :
    ∃ z ∈ box, ∀ q : Point, F (p+q) = F (z+q) := by
  have hp : (0:ℝ) < 2*π := by positivity
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hp p.1 (-π)
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hp p.2 (-π)
  rw [show -π+2*π = π by ring] at hm hn
  refine ⟨(p.1-m • (2*π),p.2-n • (2*π)),⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩,?_⟩
  intro q
  have px (y : ℝ) : Function.Periodic (fun x => F (x,y)) (2*π) := fun x => h.1 x y
  have py (x : ℝ) : Function.Periodic (fun y => F (x,y)) (2*π) := fun y => h.2 x y
  change F (p.1+q.1,p.2+q.2) = F (p.1-m • (2*π)+q.1,p.2-n • (2*π)+q.2)
  rw [sub_add_eq_add_sub,sub_add_eq_add_sub]
  exact ((px _).sub_zsmul_eq (x := p.1+q.1) m |>.trans
    ((py _).sub_zsmul_eq (x := p.2+q.2) n)).symm

lemma torus.bound (h : torus F) (hf : Continuous F) : ∃ C > (0:ℝ), ∀ p, |F p| ≤ C := by
  obtain ⟨M,hM⟩ := (compact.image hf.abs).bddAbove
  refine ⟨max 1 M,lt_max_of_lt_left one_pos,?_⟩
  intro p
  obtain ⟨z,hz,eq⟩ := h.reduce p
  have H := eq 0
  rw [add_zero,add_zero] at H
  rw [H]
  exact le_max_of_le_right (hM ⟨z,hz,rfl⟩)

lemma torus.uniform (h : torus F) (hf : Continuous F) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ p q : Point, ‖q‖ < δ → |F (p+q)-F p| < ε := by
  have hu := (isCompact_closedBall (0:Point) (π+1)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  refine ⟨min 1 δ,by positivity,?_⟩
  intro p q hq
  obtain ⟨z,hz,eq⟩ := h.reduce p
  have H := eq 0
  rw [add_zero,add_zero] at H
  rw [eq,H,← Real.dist_eq]
  rw [box_iff] at hz
  obtain ⟨hq₁,hq₂⟩ := lt_min_iff.mp hq
  exact hδ _ (by rw [Metric.mem_closedBall,dist_zero_right]; linarith [norm_add_le z q])
    z (by rw [Metric.mem_closedBall,dist_zero_right]; linarith)
    (by simpa using! hq₂)

lemma has_dir (hf : Reg F) (v p : Point) (s : ℝ) :
    HasDerivAt (fun t : ℝ => F (p+t • v)) (fderiv ℝ F (p+s • v) v) s := by
  have hs : HasDerivAt (fun t : ℝ => p+t • v) v s := by
    simpa using! (((hasDerivAt_id' s).smul_const v).const_add p)
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hs)

lemma dir_eq (hf : Reg F) (v p : Point) : dir v F p = fderiv ℝ F p v := by
  simpa only [dir,zero_smul,add_zero] using! (has_dir hf v p 0).deriv

lemma dir_reg (hf : Reg F) (v : Point) : Reg (dir v F) := by
  rw [show dir v F = (fun p => fderiv ℝ F p v) from funext (dir_eq hf v)]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma torus.dir_inv (h : torus F) (v : Point) : torus (dir v F) := by
  constructor <;> intro x y <;> unfold dir <;> congr 1 <;> funext s
  · change F (x+2*π+s*v.1,y+s*v.2) = F (x+s*v.1,y+s*v.2)
    rw [add_right_comm,h.1]
  change F (x+s*v.1,y+2*π+s*v.2) = F (x+s*v.1,y+s*v.2)
  rw [add_right_comm y,h.2]

lemma dir_sub (h : Reg F) (g : Reg G) (v : Point) :
    dir v (fun p => F p - G p) = fun p => dir v F p - dir v G p := by
  funext p
  rw [dir_eq (h.sub g),dir_eq h,dir_eq g,
    fderiv_fun_sub (h.differentiable (by simp) _) (g.differentiable (by simp) _)]
  rfl

lemma dir_add (h : Reg F) (g : Reg G) (v : Point) :
    dir v (fun p => F p + G p) = fun p => dir v F p + dir v G p := by
  funext p
  rw [dir_eq (h.add g),dir_eq h,dir_eq g,
    fderiv_fun_add (h.differentiable (by simp) _) (g.differentiable (by simp) _)]
  rfl

lemma dir_mul (h : Reg F) (g : Reg G) (v : Point) :
    dir v (fun p => F p * G p) = fun p => F p * dir v G p + G p * dir v F p := by
  funext p
  rw [dir_eq (h.mul g),dir_eq h,dir_eq g,
    fderiv_fun_mul (h.differentiable (by simp) _) (g.differentiable (by simp) _)]
  rfl

lemma jet_reg (hf : Reg F) (l : List Point) : Reg (jet l F) := by
  induction l generalizing F with
  | nil => exact hf
  | cons v l ih => exact ih (dir_reg hf v)

lemma torus.jet_inv (h : torus F) (l : List Point) : torus (jet l F) := by
  induction l generalizing F with
  | nil => exact h
  | cons v l ih => exact ih (h.dir_inv v)

end Gases.Approx.Trig

