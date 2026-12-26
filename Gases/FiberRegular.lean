module

public import Gases.FiberGraph
public import Gases.FiberTracks

@[expose] public section
/-! The original half-arc parameter is bi-Lipschitz. Tracking on an
eventual time interval suffices for the Hopf relation on any cover,
also after an arbitrary shift along the second orbit. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter MeasureTheory

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p : State} {d h ε α r b L : ℝ} {γ V : ℝ → State}

theorem LongSide.biLip (s : LongSide F Φ p d h r b L γ V)
    (a : Narrow F Φ p h α ε r) (dir : d^2 = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ u ∈ Icc (0:ℝ) b, ∀ v ∈ Icc (0:ℝ) b,
      ‖γ u - γ v‖ ≤ K * |u-v| ∧ |u-v| ≤ K * ‖γ u - γ v‖ := by
  let z : (0:ℝ) ∈ Icc 0 b := left_mem_Icc.mpr s.stop.le
  have pos (u) (hu : u ∈ Icc (0:ℝ) b) : 0 < |coord F p d (V u)| :=
    (mul_pos a.margin.1 (norm_pos_iff.mpr (s.regular u hu))).trans
      (a.cone _ (s.image _ hu) _ (s.regular _ hu) _ dir (s.contact_zero _ hu)
        (s.future _ hu)).1.1
  obtain ⟨j,hj,hpos⟩ : ∃ j : ℝ, |j| = 1 ∧ 0 < j * coord F p d (V 0) := by
    rcases (abs_pos.mp (pos 0 z)).lt_or_gt with h|h
    · exact ⟨-1,by simp,by simpa using! h⟩
    · exact ⟨1,by simp,by simpa using! h⟩
  let B := j • coord F p d
  have pv (u) (hu : u ∈ Icc (0:ℝ) b) : 0 < B (V u) := by
    change 0 < j * coord F p d (V u)
    rw [s.oriented a dir hj hpos u hu]
    exact pos u hu
  have c : ContinuousOn (fun u => B (V u)) (Icc 0 b) := B.continuous.comp_continuousOn s.cont
  obtain ⟨u₀,hu₀,low⟩ := isCompact_Icc.exists_isMinOn ⟨0,z⟩ c
  let m := B (V u₀)
  have hm : 0 < m := pv u₀ hu₀
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn s.cont
  let K := max 1 (max M (‖B‖/m))
  have hk : 1 ≤ K := le_max_left _ _
  have small : ‖B‖/m ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have big : M ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have inc (u v) (hu : u ∈ Icc (0:ℝ) b) (hv : v ∈ Icc (0:ℝ) b) (le : u ≤ v) :
      |v-u| ≤ K * ‖γ v - γ u‖ := by
    have H := intervalIntegral.integral_mono_on (μ := volume) le
      (intervalIntegrable_const (c:=m))
      ((c.mono (Icc_subset_Icc hu.1 hv.2)).intervalIntegrable_of_Icc le)
      (fun t ht => low (Icc_subset_Icc hu.1 hv.2 ht))
    rw [intervalIntegral.integral_const,smul_eq_mul,s.coordinate_integral B hu hv] at H
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small (norm_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    refine H.trans ?_
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (B.le_opNorm _))
  refine ⟨K,zero_lt_one.trans_le hk,fun u hu v hv => ⟨?_,?_⟩⟩
  · rw [←Real.norm_eq_abs]
    exact (convex_Icc 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (s.deriv u hu).hasDerivWithinAt) (fun u hu => (hM u hu).trans big) hv hu
  · rcases le_total u v with h|h
    · rw [abs_sub_comm,norm_sub_rev]; exact inc _ _ hu hv h
    · exact inc _ _ hv hu h

theorem Tracks.shifted_leaf (s : Tracks Φ d b γ) (g : GeometricConclusions F Φ)
    (N : ℕ) (dir : d^2 = 1) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) b)
    (hv : v ∈ Icc (0:ℝ) b) (t : ℝ) :
    Hopf.leaf (descend N Φ) d (proj N (γ u)) (proj N (Φ t (γ v))) := by
  obtain ⟨c,C,T,hc,hC,H⟩ := s
  refine ⟨t,c/2,half_pos hc,?_⟩
  filter_upwards [eventually_ge_atTop (T-d*t),
    eventually_ge_atTop ((C*|u-v| - c*(d*t))/(c/2))] with z hz hz'
  rw [proj_flow g.periods g.flow.toCompleteFlow,proj_flow g.periods g.flow.toCompleteFlow,
    g.flow.action,add_comm (d*z) t,show t+d*z = d*(z+d*t) by linear_combination -t*dir]
  refine (proj_dist_le N _ _).trans ((H u hu v hv (z+d*t) (by linarith)).trans ?_)
  have h : C*|u-v| ≤ exp ((c/2)*z + c*(d*t)) := by
    have H := (div_le_iff₀ (half_pos hc)).mp hz'
    linarith [Real.add_one_le_exp ((c/2)*z + c*(d*t))]
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [←exp_add]
  congr 1
  ring

theorem Tracks.on_leaf (s : Tracks Φ d b γ) (g : GeometricConclusions F Φ)
    (N : ℕ) (dir : d^2 = 1) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) b)
    (hv : v ∈ Icc (0:ℝ) b) :
    Hopf.leaf (descend N Φ) d (proj N (γ u)) (proj N (γ v)) := by
  simpa only [g.flow.start] using! s.shifted_leaf g N dir hu hv 0

end Gases.Surface
