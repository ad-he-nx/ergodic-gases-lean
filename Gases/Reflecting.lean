module

public import Gases.Models

public import Gases.Metric
public import Gases.Interval
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
/-! The smooth interval interaction on the unfolded configuration space. -/
noncomputable section
namespace Gases.Surface
open Real Set Filter Topology Pole
open scoped ContDiff

variable {P : ℝ → ℝ → ℝ} {e x y t : ℝ}

theorem wall_smooth : ContDiff ℝ ∞ W := by
  have hc : ContDiff ℝ ∞ (fun z => 2*d (cos z)) := by unfold d; fun_prop
  exact contDiff_const.div hc (fun z => mul_ne_zero (by norm_num) (d_pos _).ne')

theorem V_smooth (d : Data P t e) : ContDiff ℝ ∞ (fun p : Point => V P t e p.1 p.2) :=
  (((A_smooth d).neg.sub (wall_smooth.comp contDiff_fst)).sub (wall_smooth.comp contDiff_snd))

theorem V_swap (d : Data P t e) (x y : ℝ) : V P t e x y = V P t e y x := by
  unfold V; rw [swap d];ring

theorem V_diagonal (d : Data P t e) (x : ℝ) : V P t e x x = 0 := by
  rw [V,A_exterior d (fun h => (mul_self_nonneg _).not_gt h.1),f_diag]
  unfold W; ring

theorem total_potential (P : ℝ → ℝ → ℝ) (t e x y : ℝ) :
    W x + W y + V P t e x y = -A P t e x y := by unfold V; ring

theorem V_turn (d : Data P t e) (x y : ℝ) : V P t e (π-x) (π-y) = V P t e x y := by
  have he : A P t e (π-x) (π-y) = A P t e x y := by
    rw [show π-x = -x+π by ring, show π-y = -y+π by ring,translate d,reflect d,reflect₂ d]
  unfold V
  rw [he]; simp [W,Gases.d,cos_pi_sub]

lemma coord_direct (e : ℝ) (hx : x ∈ Ioo (-(π/2)) (π/2)) :
    localCoord e =ᶠ[𝓝 x] fun z => e⁻¹*z := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  rw [localCoord,arcsin_sin hz.1.le hz.2.le,div_eq_inv_mul]

lemma interval_in_cap (d : Data P t e) (hx : 0 < x) (hxy : x < y) (hy : y < π)
    (h : cos x * cos y < 0 ∧ radius e x y ≤ 4) :
    0 < deriv (fun z => V P t e z y) x := by
  have hl := cos_lt_cos_of_nonneg_of_le_pi hx.le hy.le hxy
  have hp : 0 < cos x := by
    rcases mul_neg_iff.mp h.1 with h|h
    · exact h.1
    exact h.2.trans hl
  have hm : x < π/2 := by
    by_contra! h'
    have hc := cos_le_cos_of_nonneg_of_le_pi (by positivity) (hxy.trans hy).le h'
    rw [cos_pi_div_two] at hc
    exact hp.not_ge hc
  have hs := sin_pos_of_pos_of_lt_pi hx (hxy.trans hy)
  have he := d.scale.1
  have co := coord_direct e (x := x) ⟨by linarith [pi_pos],hm⟩
  have hv := (inside_near d h.1 h.2).comp_tendsto
    (show Tendsto (fun z => (z,y)) (𝓝 x) (𝓝 (x,y)) from
      (continuous_id.prodMk continuous_const).continuousAt)
  have eq : (fun z => metricLog P t e z y) =ᶠ[𝓝 x]
      (fun z => P (e⁻¹*z) (localCoord e y)) := by
    filter_upwards [hv,co] with z hz hc
    exact hz.trans (congrArg (fun u => P u (localCoord e y)) hc)
  have hpos : 0 < localCoord e x := co.eq_of_nhds.symm ▸ (mul_pos (inv_pos.mpr he) hx)
  have hd := neg_of_mul_neg_right (d.cap.direct _ _ hpos.ne' h.2) hpos.le
  rw [co.eq_of_nhds] at hd
  have hneg : deriv (fun z => metricLog P t e z y) x < 0 := by
    rw [eq.deriv_eq,deriv_comp_mul_left e⁻¹ (fun z => P z (localCoord e y)),smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr he) hd
  have dh := ((((differentiableAt_of_deriv_ne_zero hneg.ne).hasDerivAt.const_mul 2).exp.neg).sub
    (wall_deriv x)).sub_const (W y)
  unfold V A
  erw [dh.deriv]
  apply sub_pos.mpr
  exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs)
    (div_pos hp (by norm_num))) (sq_pos_of_pos (d_pos _))).trans
      (neg_pos.mpr (mul_neg_of_pos_of_neg (exp_pos _) (mul_neg_of_pos_of_neg (by norm_num) hneg)))

theorem interval_first (d : Data P t e) (hx : 0 < x) (hxy : x < y) (hy : y < π) :
    0 < deriv (fun z => V P t e z y) x := by
  by_cases h : cos x*cos y < 0 ∧ radius e x y ≤ 4
  · exact interval_in_cap d hx hxy hy h
  have hv := (outside_A_near d h).comp_tendsto
    (show Tendsto (fun z => (z,y)) (𝓝 x) (𝓝 (x,y)) from
      (continuous_id.prodMk continuous_const).continuousAt)
  have eq : (fun z => V P t e z y) =ᶠ[𝓝 x] fun z => extV z y t := by
    filter_upwards [hv] with z hz
    change A P t e z y = 1/f (cos z) (cos y) t at hz
    rw [V,extV,hz,neg_div]
  rw [eq.deriv_eq]
  exact (interval_force d.param hx hxy hy).1

theorem interval_signs (d : Data P t e) (hx : 0 < x) (hxy : x < y) (hy : y < π) :
    0 < deriv (fun z => V P t e z y) x ∧ deriv (fun z => V P t e x z) y < 0 := by
  refine ⟨interval_first d hx hxy hy,?_⟩
  have h := interval_first d (x := π-y) (y := π-x) (by linarith) (by linarith) (by linarith)
  have eq : (fun z => V P t e x z) = fun z => V P t e (π-z) (π-x) := by
    funext z; rw [V_turn d,V_swap d]
  rw [eq,deriv_comp_const_sub (fun z => V P t e z (π-x))]
  exact neg_lt_zero.mpr h

end Gases.Surface
