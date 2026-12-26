module

public import Gases.FiberSide

@[expose] public section
/-! Projection of a transverse half-arc onto its principal frame
coordinate. Bounds on secants follow by integrating along the arc. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter MeasureTheory

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p : State} {d h ε α r b L j R₀ : ℝ} {γ V : ℝ → State}

structure SideGraph (F : ℝ → ℝ → ℝ) (p : State) (d j κ ε M r : ℝ) (γ : ℝ → State) : Prop where
  own : ∀ s ∈ Icc (0:ℝ) r, coord F p d (γ s - γ 0) = j*s
  cross : ∀ s ∈ Icc (0:ℝ) r, ∀ t ∈ Icc (0:ℝ) r,
    |coord F p (-d) (γ s - γ t)| ≤ κ * |s-t|
  center : ∀ s ∈ Icc (0:ℝ) r, ∀ t ∈ Icc (0:ℝ) r,
    |contact F p (γ s - γ t)| ≤ ε * |s-t|
  lip : ∀ s ∈ Icc (0:ℝ) r, ∀ t ∈ Icc (0:ℝ) r, ‖γ s - γ t‖ ≤ M * |s-t|

namespace LongSide

variable (s : LongSide F Φ p d h r b L γ V)
include s

lemma continuous_arc : ContinuousOn γ (Icc 0 b) :=
  fun u hu => (s.deriv u hu).continuousAt.continuousWithinAt

lemma coordinate_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : State →L[ℝ] E) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) b) (hv : v ∈ Icc (0:ℝ) b) :
    (∫ t in u..v, A (V t)) = A (γ v - γ u) := by
  have sub : uIcc u v ⊆ Icc (0:ℝ) b := uIcc_subset_Icc hu hv
  rw [map_sub]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => A (γ t))
    (fun t ht => A.hasFDerivAt.comp_hasDerivAt _ (s.deriv _ (sub ht)))
    ((A.continuous.comp_continuousOn (s.cont.mono sub)).intervalIntegrable)

lemma integrate_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : State →L[ℝ] E) (B : State →L[ℝ] ℝ) {k : ℝ} (hk : 0 ≤ k)
    (bound : ∀ t ∈ Icc (0:ℝ) b, ‖A (V t)‖ ≤ k * B (V t))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) b) (hv : v ∈ Icc (0:ℝ) b) :
    ‖A (γ v - γ u)‖ ≤ k * |B (γ v - γ u)| := by
  have H (u v : ℝ) (hu : u ∈ Icc (0:ℝ) b) (hv : v ∈ Icc (0:ℝ) b) (e : u ≤ v) :
      ‖A (γ v - γ u)‖ ≤ k * |B (γ v - γ u)| := by
    have sub : Icc u v ⊆ Icc (0:ℝ) b := Icc_subset_Icc hu.1 hv.2
    have a := (A.continuous.comp_continuousOn (s.cont.mono sub)).norm
    have c := continuousOn_const (c:=k) |>.mul (B.continuous.comp_continuousOn (s.cont.mono sub))
    rw [←s.coordinate_integral A hu hv,←s.coordinate_integral B hu hv]
    refine (intervalIntegral.norm_integral_le_integral_norm e).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hk)
    rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on e (a.intervalIntegrable_of_Icc e)
      (c.intervalIntegrable_of_Icc e) (fun u hu => bound u (sub hu))
  rcases le_total u v with h|h
  · exact H u v hu hv h
  · rw [← neg_sub (γ u),map_neg,map_neg,norm_neg,abs_neg]
    exact H v u hv hu h

lemma oriented (a : Narrow F Φ p h α ε r) (dir : d^2 = 1)
    (hj : |j| = 1) (pos : 0 < j * coord F p d (V 0))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) b) : j * coord F p d (V t) = |coord F p d (V t)| := by
  have ne (u) (hu : u ∈ Icc (0:ℝ) b) : j * coord F p d (V u) ≠ 0 := by
    have h := (a.cone _ (s.image _ hu) _ (s.regular _ hu) _ dir
      (s.contact_zero _ hu) (s.future _ hu)).1.1
    have hp := (mul_pos a.margin.1 (norm_pos_iff.mpr (s.regular _ hu))).trans h
    exact mul_ne_zero (abs_pos.mp (hj.symm ▸ zero_lt_one)) (abs_pos.mp hp)
  have hc : ContinuousOn (fun u => j * coord F p d (V u)) (Icc 0 b) :=
    continuousOn_const.mul ((coord F p d).continuous.comp_continuousOn s.cont)
  have h : 0 < j * coord F p d (V t) := by
    by_contra! h
    obtain ⟨u,hu,he⟩ := isPreconnected_Icc.intermediate_value ht
      (left_mem_Icc.mpr s.stop.le) hc (show (0:ℝ) ∈ Icc _ _ from ⟨h,pos.le⟩)
    exact ne u hu he
  rw [← abs_of_pos h,abs_mul,hj,one_mul]

theorem projected (g : GeometricConclusions F Φ) (a : Narrow F Φ p h α ε r)
    (dir : d^2 = 1) (hj : |j| = 1) (pos : 0 < j * coord F p d (V 0))
    (_hr : 0 < R₀) (hL : R₀ ≤ α*L) :
    ∃ Γ : ℝ → State, SideGraph F p d j (1-α) ε (α⁻¹) R₀ Γ ∧ Γ 0 = γ 0 ∧
      ∀ t ∈ Icc (0:ℝ) R₀, ∃ u ∈ Icc (0:ℝ) b, Γ t = γ u := by
  let B := j • coord F p d
  have Bv (t) (ht : t ∈ Icc (0:ℝ) b) : B (V t) = |coord F p d (V t)| := s.oriented a dir hj pos t ht
  have bound (t) (ht : t ∈ Icc (0:ℝ) b) := a.cone _ (s.image _ ht) _ (s.regular _ ht) _
    dir (s.contact_zero _ ht) (s.future _ ht)
  let f (u) := B (γ u - γ 0)
  have f₀ : f 0 = 0 := by simp [f]
  have z : (0:ℝ) ∈ Icc 0 b := left_mem_Icc.mpr s.stop.le
  have hi : R₀ ≤ f b := by
    refine (hL.trans (mul_le_mul_of_nonneg_left s.length a.margin.1.le)).trans ?_
    have c := (coneSpeed_cont g d).comp_continuousOn (s.continuous_arc.prodMk s.cont)
    unfold f sideLength
    rw [←s.coordinate_integral B z (right_mem_Icc.mpr s.stop.le),←intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on s.stop.le
      ((continuousOn_const.mul c).intervalIntegrable_of_Icc s.stop.le)
      ((B.continuous.comp_continuousOn s.cont).intervalIntegrable_of_Icc s.stop.le) ?_
    intro t ht
    rw [Bv _ ht]
    exact (bound _ ht).1.2.2.2.le
  have fc : ContinuousOn f (Icc 0 b) :=
    B.continuous.comp_continuousOn (s.continuous_arc.sub continuousOn_const)
  have pick (t : ℝ) : ∃ u ∈ Icc (0:ℝ) b, (t = 0 → u = 0) ∧ (t ∈ Icc 0 R₀ → f u = t) := by
    by_cases h : t = 0
    · exact ⟨0,z,fun _ => rfl,fun _ => f₀.trans h.symm⟩
    by_cases ht : t ∈ Icc 0 R₀
    · obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc s.stop.le fc
        (show t ∈ Icc (f 0) (f b) from ⟨f₀.le.trans ht.1,ht.2.trans hi⟩)
      exact ⟨u,hu,fun e => (h e).elim,fun _ => hu'⟩
    exact ⟨0,z,fun _ => rfl,fun e => (ht e).elim⟩
  choose τ hτ hz he using pick
  let Γ (t) := γ (τ t)
  have eq : Γ 0 = γ 0 := by unfold Γ; rw [hz 0 rfl]
  have eqB (u) (hu : u ∈ Icc (0:ℝ) R₀) (v) (hv : v ∈ Icc (0:ℝ) R₀) :
      B (Γ u - Γ v) = u-v := by
    unfold Γ
    rw [show γ (τ u) - γ (τ v) = (γ (τ u)-γ 0) - (γ (τ v)-γ 0) by abel,
      map_sub,show B _ = u from he _ hu,show B _ = v from he _ hv]
  refine ⟨Γ,⟨fun u hu => ?_,fun u hu v hv => ?_,fun u hu v hv => ?_,fun u hu v hv => ?_⟩,
    eq,fun t _ => ⟨τ t,hτ t,rfl⟩⟩
  · have H : j * coord F p d (Γ u - γ 0) = u := he u hu
    have H' := congrArg (fun x => j*x) H
    simp only [← mul_assoc,← pow_two,show j^2 = 1 from by rw [←sq_abs,hj,one_pow],one_mul] at H'
    rw [eq]
    exact H'
  · rw [←eqB u hu v hv,←Real.norm_eq_abs]
    exact s.integrate_bound (coord F p (-d)) B (sub_nonneg.mpr a.margin.2.le)
      (fun t ht => by rw [Bv _ ht,Real.norm_eq_abs]; exact (bound t ht).1.2.1.le) (hτ v) (hτ u)
  · rw [←eqB u hu v hv,←Real.norm_eq_abs]
    exact s.integrate_bound (contactLin F p) B a.tolerance.le
      (fun t ht => by rw [Bv _ ht,Real.norm_eq_abs]; exact (bound t ht).2) (hτ v) (hτ u)
  · rw [←eqB u hu v hv]
    exact s.integrate_bound (ContinuousLinearMap.id ℝ State) B (inv_pos.mpr a.margin.1).le
      (fun t ht => by rw [Bv _ ht,le_inv_mul_iff₀ a.margin.1]; exact (bound t ht).1.1.le)
      (hτ v) (hτ u)

end LongSide
end Gases.Surface
