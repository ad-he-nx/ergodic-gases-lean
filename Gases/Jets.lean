module

public import Gases.Remainder

@[expose] public section
/-! Compactness gives a single small scale for control of the coordinate
second derivatives on the entire scaled disk. -/
noncomputable section
namespace Gases.Pole
open Real Set Filter Topology
open scoped ContDiff

def dx (F : Space → ℝ) (z : Space) := deriv (fun x => F (z.1,x,z.2.2)) z.2.1
def dy (F : Space → ℝ) (z : Space) := deriv (fun y => F (z.1,z.2.1,y)) z.2.2

variable {F : Space → ℝ} {z : Space}

lemma dx_eq (h : DifferentiableAt ℝ F z) :
    dx F z = fderiv ℝ F z (0,1,0) :=
  (h.hasFDerivAt.comp_hasDerivAt z.2.1
    ((hasDerivAt_const _ z.1).prodMk ((hasDerivAt_id' _).prodMk
      (hasDerivAt_const _ z.2.2)))).deriv

lemma dy_eq (h : DifferentiableAt ℝ F z) :
    dy F z = fderiv ℝ F z (0,0,1) :=
  (h.hasFDerivAt.comp_hasDerivAt z.2.2
    ((hasDerivAt_const _ z.1).prodMk ((hasDerivAt_const _ z.2.1).prodMk
      (hasDerivAt_id' _)))).deriv

lemma dx_reg {n : ℕ} (h : ContDiffAt ℝ (n+1) F z) : ContDiffAt ℝ n (dx F) z := by
  apply (h.fderiv_right_succ.clm_apply (contDiffAt_const (c := ((0,1,0) : Space)))).congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with p hp using dx_eq (hp.differentiableAt (by simp))

lemma dy_reg {n : ℕ} (h : ContDiffAt ℝ (n+1) F z) : ContDiffAt ℝ n (dy F) z := by
  apply (h.fderiv_right_succ.clm_apply (contDiffAt_const (c := ((0,0,1) : Space)))).congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with p hp using dy_eq (hp.differentiableAt (by simp))

def small (F : Space → ℝ) (z : Space) : Prop :=
  ContDiffAt ℝ 2 F z ∧ |z.1^2 * dx (dx F) z| < 1/12 ∧ |z.1^2 * dy (dy F) z| < 1/12

lemma near_zero {p : Point} (h : ContDiffAt ℝ ∞ F (0,p)) :
    ∀ᶠ z in 𝓝 ((0,p):Space), small F z := by
  have hh : ContDiffAt ℝ 2 F (0,p) := h.of_le (WithTop.coe_le_coe.mpr le_top)
  have ex := (dx_reg (n := 0) (dx_reg (n := 1) hh)).continuousAt
  have ey := (dy_reg (n := 0) (dy_reg (n := 1) hh)).continuousAt
  have c : ContinuousAt (fun z : Space => z.1^2) (0,p) := by fun_prop
  have hx : ∀ᶠ z in 𝓝 ((0,p):Space), |z.1^2*dx (dx F) z| < 1/12 :=
    (c.mul ex).abs.eventually (gt_mem_nhds (by norm_num))
  have hy : ∀ᶠ z in 𝓝 ((0,p):Space), |z.1^2*dy (dy F) z| < 1/12 :=
    (c.mul ey).abs.eventually (gt_mem_nhds (by norm_num))
  exact (hh.eventually (by simp)).and (hx.and hy)

def box : Set Point := Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2

lemma in_box {x y : ℝ} (h : r2 x y ≤ 4) : (x,y) ∈ box := by
  unfold r2 at h
  exact ⟨⟨by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg y]⟩,
    ⟨by nlinarith [sq_nonneg x],by nlinarith [sq_nonneg x]⟩⟩

lemma uniform_small (h : ∀ x y, ContDiffAt ℝ ∞ F (0,x,y)) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ p ∈ box, small F (e,p) := by
  have hb : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hsub : ({0} : Set ℝ) ×ˢ box ⊆ interior {z | small F z} := by
    rintro ⟨e,x,y⟩ ⟨he,_⟩
    change e = 0 at he
    subst e
    exact mem_interior_iff_mem_nhds.mpr (near_zero (h x y))
  obtain ⟨u,v,hu,_,hz,hv,w⟩ := generalized_tube_lemma isCompact_singleton hb isOpen_interior hsub
  filter_upwards [hu.mem_nhds (hz (mem_singleton (0:ℝ)))] with e he
  intro p hp
  have H : (e,p) ∈ interior {z | small F z} := w ⟨he,hv hp⟩
  exact (show (e,p) ∈ {z | small F z} from interior_subset H)

theorem uniform_correction {C L : ℝ → ℝ} (hC : AnalyticAt ℝ C 0) (hL : AnalyticAt ℝ L 0) (t : ℝ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ p ∈ box, small (correction C L t) (e,p) :=
  uniform_small (correction_smooth hC hL t)

end Gases.Pole
