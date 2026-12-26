module

public import Gases.Construction
public import Gases.Stability

@[expose] public section
/-! A uniform one-sided slope at ties. This quantitative refinement of the
local construction is needed for stability of the square forces. -/
noncomputable section
namespace Gases.Pole
open Real Set Filter Topology
open scoped ContDiff
set_option maxHeartbeats 600000

variable {C L : ℝ → ℝ} {e x y t : ℝ} {F : Space → ℝ}

def TieMargin (P : ℝ → ℝ → ℝ) (m : ℝ) : Prop :=
  ∀ x y, 0 < x → 2*r2 x y ≤ 4 →
    deriv (fun z => P (z+y) (z-y)) x ≤ -(m*x)

lemma chart_margin (he : e ∈ Ioo (0:ℝ) (1/2))
    (hx : 0 < x) (hr : 2*r2 x y ≤ 4) (h : ∀ p ∈ box, small F (e,p))
    (hs : ∀ z, F (e,-z,y) = F (e,z,y)) :
    deriv (fun z => chart F 2 e z y) x ≤ -(1/4*x) := by
  have r : 0 < r2 x y := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg _)
  have b := in_box (show r2 x y ≤ 4 by linarith)
  obtain ⟨d,hd,hd'⟩ := axis_estimate h hs b hx.ne'
  rw [(dchart (by norm_num : (1:ℝ) ≤ 2) he.1 r (h _ b).1).deriv]
  have ee : e^2 < 1/4 := by nlinarith [he.1,he.2]
  have hu : 1/2 ≤ 1/r2 x y := (le_div_iff₀ r).mpr (by linarith)
  have a : -1/r2 x y + e^2*2/6 + e^2*d ≤ -(1/4) := by
    rw [neg_div]
    linarith [mul_lt_mul_of_pos_left (abs_lt.mp hd').2 (sq_pos_of_pos he.1)]
  linear_combination mul_le_mul_of_nonneg_right a hx.le + e^2*hd

lemma radial_margin {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    ∃ b > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 4, Cap.radialSlope a s ≤ -b := by
  have hg : ContinuousOn (Cap.radialSlope a) (Icc (0:ℝ) 4) := by
    intro s hs
    exact (Cap.slope_smooth ha (by linarith [hs.1] : -1 < s)).continuousAt.continuousWithinAt
  obtain ⟨s,hs,maxi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hg
  have neg := Cap.inward_force ha hu hs.1 hs.2
  rw [(Cap.radial_deriv ha (by linarith [hs.1] : -1 < s)).deriv] at neg
  exact ⟨_,neg_pos.mpr neg,fun z hz => by rw [neg_neg]; exact maxi hz⟩

lemma joined_margin (hC : AnalyticAt ℝ C 0) (hc : CosExp C) (hL : AnalyticAt ℝ L 0) (t : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ m > (0:ℝ), TieMargin (joined C L t e) m := by
  filter_upwards [(rotating_small hC hL t).filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with e h he
  obtain ⟨hp,hu⟩ := radius_bounds he
  obtain ⟨b,hb,hb'⟩ := radial_margin hp hu
  refine ⟨min (1/4) (16*b),by positivity,?_⟩
  intro x y hx hr
  have co : Continuous (fun z => 2*r2 z y) := by unfold r2; fun_prop
  have rot : ∀ z, r2 (z+y) (z-y) = 2*r2 z y := by intro z; unfold r2; ring
  rcases lt_or_ge (2*r2 x y) 1 with hl | hl
  · have hq : (fun z => joined C L t e (z+y) (z-y)) =ᶠ[𝓝 x]
        (fun z => Cap.radial (e^2/4) (4*(2*r2 z y))) := by
      filter_upwards [co.continuousAt.eventually (gt_mem_nhds hl)] with z hz
      have hle : r2 (z+y) (z-y) ≤ 1 := (rot z).trans_le hz.le
      rw [joined,inner_correction C L t e hle,mul_zero,add_zero,rot]
    have hn : 0 ≤ 4*(2*r2 x y) := by unfold r2; positivity
    have d := (Cap.radial_deriv hp (show -1 < 4*(2*r2 x y) by linarith)).comp x
      (((dr2 x y).const_mul 2).const_mul 4)
    rw [hq.deriv_eq]
    erw [d.deriv]
    have hs := hb' _ ⟨hn,by linarith⟩
    linarith [mul_le_mul_of_nonneg_right hs hx.le,
      mul_le_mul_of_nonneg_right (min_le_right (1/4) (16*b)) hx.le]
  · have hq : (fun z => joined C L t e (z+y) (z-y)) =ᶠ[𝓝 x]
        (fun z => chart (rotate (correction C L t)) 2 e z y) := by
      filter_upwards [co.continuousAt.eventually (lt_mem_nhds
        (by linarith : 1/2 < 2*r2 x y))] with z hz
      rw [chart_rotated]
      exact joined_outer C L t he (hz.trans_eq (rot z).symm)
    rw [hq.deriv_eq]
    exact (chart_margin he hx hr h (fun z => (corr_symmetric hc he.1.ne' L t z y).2)).trans
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le))

theorem data_margin (ht : Param t) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P, Surface.Data P t e ∧ ∃ m > (0:ℝ), TieMargin P m := by
  obtain ⟨C,hC,hc⟩ := cosine_remainder
  obtain ⟨L,hL,hl⟩ := log_remainder
  filter_upwards [joined_curvature hC hL t,joined_forces hC hc hL t,
    joined_margin hC hc hL t,Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),
    Ioo_mem_nhdsGT (by positivity : (0:ℝ) < π/8)] with e hK hF hm he he'
  refine ⟨joined C L t e,⟨ht,he',?_⟩,hm⟩
  refine ⟨?_,?_,fun _ _ hr => joined_smooth ht hc hl he he'.2 hr,
    fun _ _ hr => joined_core C L t he.1 hr,?_,hK,
    fun x y hx => (hF x y hx).1,fun x y hx => (hF x y hx).2⟩
  · intro x y
    rw [joined,joined,(corr_symmetric hc he.1.ne' L t x y).1]
    simp [r2]
  · intro x y
    have hr : r2 x y = r2 y x := add_comm _ _
    rw [joined,joined,hr,corr_equal (C := C) hc he.1.ne' hr (f_reflect _ _ t)]
  intro x y hr
  have h := hr.1
  rw [joined_outer C L t he (by linarith : 1/2 < r2 x y)]
  exact outer_correction hc hl t he.1.ne' h (den_pos ht he' (by linarith) hr.2)

end Gases.Pole
