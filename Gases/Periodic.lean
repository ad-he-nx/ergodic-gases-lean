module

public import Gases.Models

public import Gases.Reflecting
public import Gases.Square

@[expose] public section
/-! The smooth displacement potential in the square, with all ties included. -/
noncomputable section
namespace Gases.Surface
open Real Set Filter Topology Pole
open scoped ContDiff

set_option maxHeartbeats 600000

variable {P : ℝ → ℝ → ℝ} {e z w t : ℝ}

theorem U_smooth (d : Data P t e) : ContDiff ℝ ∞ (fun p : Point => U P t e p.1 p.2) := by
  have H : ContDiff ℝ ∞ (fun p : Point => (p.1+p.2,p.1-p.2)) := by fun_prop
  exact ((A_smooth d).comp H).neg

theorem U_swap (d : Data P t e) (z w : ℝ) : U P t e z w = U P t e w z := by
  unfold U
  rw [add_comm z w, show z-w = -(w-z) by ring,reflect₂ d]

theorem U_even₂ (d : Data P t e) (z w : ℝ) : U P t e z (-w) = U P t e z w := by
  rw [U,U,sub_neg_eq_add,← sub_eq_add_neg,swap d]

theorem U_even (d : Data P t e) (z w : ℝ) : U P t e (-z) w = U P t e z w := by
  rw [U_swap d,U_even₂ d,U_swap d]

theorem U_period (d : Data P t e) (z w : ℝ) : U P t e (z+π) w = U P t e z w := by
  rw [U,U,show z+π+w = z+w+π by ring,show z+π-w = z-w+π by ring,translate d]

theorem U_period₂ (d : Data P t e) (z w : ℝ) : U P t e z (w+π) = U P t e z w := by
  rw [U_swap d,U_period d,U_swap d]

theorem U_zeros (d : Data P t e) (w : ℝ) :
    deriv (fun z => U P t e z w) 0 = 0 ∧ deriv (fun z => U P t e z w) (π/2) = 0 ∧
    deriv (fun z => U P t e z w) (-(π/2)) = 0 := by
  apply square_zeros _ (fun z => U_even d z w) (fun z => U_period d z w)
  have H : ContDiff ℝ ∞ (fun z : ℝ => (z,w)) := by fun_prop
  exact ((U_smooth d).comp H).differentiable (by simp)

def tied (e x : ℝ) := e⁻¹*(π/2-x)

lemma fold_square (e : ℝ) (ha : z+w ∈ Ioo (π/2) π) (hb : z-w ∈ Ioo (-(π/2)) (π/2)) :
    localCoord e (z+w) = tied e z + tied e w ∧
    localCoord e (z-w) = -(tied e z - tied e w) := by
  unfold localCoord tied
  rw [← sin_pi_sub (z+w), arcsin_sin (by linarith [ha.2,pi_pos] : -(π/2) ≤ π-(z+w))
    (by linarith [ha.1]), arcsin_sin hb.1.le hb.2.le]
  constructor <;> ring

lemma square_in_cap (d : Data P t e) (hz : z ∈ Ioo (0:ℝ) (π/2))
    (hw : w ∈ Icc (0:ℝ) (π/2))
    (h : cos (z+w)*cos (z-w) < 0 ∧ radius e (z+w) (z-w) ≤ 4) :
    deriv (fun u => U P t e u w) z < 0 := by
  have hb : z-w ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [hz.1,hw.2],by linarith [hz.2,hw.1]⟩
  have neg := neg_of_mul_neg_left h.1 (cos_pos_of_mem_Ioo hb).le
  have ha : z+w ∈ Ioo (π/2) π := by
    refine ⟨?_,by linarith [hz.2,hw.2]⟩
    by_contra! hle
    exact neg.not_ge (cos_nonneg_of_mem_Icc ⟨by linarith [hz.1,hw.1,pi_pos],hle⟩)
  have he := d.scale.1
  have hp : 0 < tied e z := mul_pos (inv_pos.mpr he) (sub_pos.mpr hz.2)
  have hr : 2*r2 (tied e z) (tied e w) ≤ 4 := by
    have H := h.2
    rw [radius,(fold_square e ha hb).1,(fold_square e ha hb).2] at H
    unfold r2 at H ⊢
    linarith
  let f := fun u => P (u+tied e w) (u-tied e w)
  have df : deriv f (tied e z) < 0 := neg_of_mul_neg_right (d.cap.rotated _ _ hp.ne' hr) hp.le
  let g := fun u => metricLog P t e (u+w) (u-w)
  have heq : g =ᶠ[𝓝 z] fun u => f (e⁻¹*(π/2-u)) := by
    have hv := (inside_near d h.1 h.2).comp_tendsto
      (show Tendsto (fun u => (u+w,u-w)) (𝓝 z) (𝓝 (z+w,z-w)) from
        ((continuous_id.add continuous_const).prodMk (continuous_id.sub continuous_const)).continuousAt)
    have h₁ : ∀ᶠ u in 𝓝 z, u+w ∈ Ioo (π/2) π :=
      (continuous_id.add continuous_const).continuousAt.eventually (Ioo_mem_nhds ha.1 ha.2)
    have h₂ : ∀ᶠ u in 𝓝 z, u-w ∈ Ioo (-(π/2)) (π/2) :=
      (continuous_id.sub continuous_const).continuousAt.eventually (Ioo_mem_nhds hb.1 hb.2)
    filter_upwards [hv,h₁,h₂] with u hu hu₁ hu₂
    change g u = P (localCoord e (u+w)) (localCoord e (u-w)) at hu
    rw [hu,(fold_square e hu₁ hu₂).1,(fold_square e hu₁ hu₂).2,cap_even₂ d]
    rfl
  have dp : 0 < deriv g z := by
    rw [heq.deriv_eq,deriv_comp_const_sub (fun u => f (e⁻¹*u)),deriv_comp_mul_left,smul_eq_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr he) df)
  have HD := (((differentiableAt_of_deriv_ne_zero dp.ne').hasDerivAt.const_mul 2).exp).neg
  exact HD.deriv.trans_lt (neg_lt_zero.mpr (mul_pos (exp_pos _) (mul_pos (by norm_num) dp)))

lemma square_positive_coord (d : Data P t e) (hz : z ∈ Ioo (0:ℝ) (π/2))
    (hw : w ∈ Icc (0:ℝ) (π/2)) : deriv (fun u => U P t e u w) z < 0 := by
  by_cases h : cos (z+w)*cos (z-w) < 0 ∧ radius e (z+w) (z-w) ≤ 4
  · exact square_in_cap d hz hw h
  have hv := (outside_A_near d h).comp_tendsto
    (show Tendsto (fun u => (u+w,u-w)) (𝓝 z) (𝓝 (z+w,z-w)) from
      ((continuous_id.add continuous_const).prodMk (continuous_id.sub continuous_const)).continuousAt)
  have eq : (fun u => U P t e u w) =ᶠ[𝓝 z] fun u => extU u w t := by
    filter_upwards [hv] with u hu
    change A P t e (u+w) (u-w) = 1/f (cos (u+w)) (cos (u-w)) t at hu
    rw [U,square_pullback,hu,neg_div]
  rw [eq.deriv_eq]
  have pf := square_force₁ d.param w (abs_pos.mpr hz.1.ne') (by rw [abs_of_pos hz.1]; exact hz.2)
  rw [neg_mul] at pf
  exact neg_of_mul_neg_right (neg_pos.mp pf) hz.1.le

theorem square_first (d : Data P t e) (hz : 0 < |z|) (hz' : |z| < π/2) (hw : |w| ≤ π/2) :
    0 < -z * deriv (fun u => U P t e u w) z := by
  have en : (fun u => U P t e u w) = (fun u => U P t e u |w|) := by
    funext u; rcases le_total 0 w with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,U_even₂ d]
  rw [en]
  have hd := square_positive_coord d (show |z| ∈ Ioo (0:ℝ) (π/2) from ⟨hz,hz'⟩)
    (show |w| ∈ Icc (0:ℝ) (π/2) from ⟨abs_nonneg _,hw⟩)
  rcases lt_or_gt_of_ne (abs_pos.mp hz) with neg|pos
  · rw [abs_of_neg neg] at hd
    have eq : (fun u => U P t e u |w|) = fun u => U P t e (-u) |w| :=
      funext (fun u => (U_even d u _).symm)
    rw [eq,deriv_comp_neg (fun u => U P t e u |w|)]
    exact mul_pos (neg_pos.mpr neg) (neg_pos.mpr hd)
  · rw [abs_of_pos pos] at hd
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr pos) hd

theorem square_second (d : Data P t e) (hw : 0 < |w|) (hw' : |w| < π/2) (hz : |z| ≤ π/2) :
    0 < -w * deriv (fun v => U P t e z v) w := by
  rw [show (fun v => U P t e z v) = fun v => U P t e v z from funext (fun v => U_swap d z v)]
  exact square_first d hw hw' hz

end Gases.Surface
