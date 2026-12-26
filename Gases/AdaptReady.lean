module

public import Gases.AdaptCompact
public import Gases.AdaptHolonomy
public import Gases.AdaptControl
public import Gases.AdaptFiberFrame
public import Gases.ACReturn

@[expose] public section
/-! Transversality provides recurrent comparison blocks at arbitrary
positive exponential loss. -/
noncomputable section
namespace Gases.Adaptive
open MeasureTheory Set Real Topology Filter Surface Pole ODE Metric AC
open Returns (width width_pos)
open scoped ENNReal NNReal

variable [Mask] {Φ : ℝ → State → State} {F : ℝ → ℝ → ℝ} {σ ε B k : ℝ}
  {p v w x y : State} {N : ℕ}

lemma vertical_alt (g : Geo F Φ) (pair : Opposite F Φ p v w σ) :
    ∃ κ L : ℝ, 0 < κ ∧ 1 ≤ L ∧ ∀ x : State,
      ‖x‖ ≤ L * ‖x.1‖ ∨ κ*‖x‖ ≤ |area F p x v| := by
  have hj : 0 < |J F p v| := by
    refine abs_pos.mpr fun h => ?_
    have H := pair.neg
    simp [quadratic,h] at H
  obtain ⟨K,hK,_,H⟩ := frame_functional_bound g
  let L := max 1 (2 * K * ‖v‖ / |J F p v|)
  have a : 1 ≤ L := le_max_left _ _
  refine ⟨|J F p v|/2,L,half_pos hj,a,fun x => or_iff_not_imp_left.mpr ?_⟩
  intro hn
  have h : ‖x.1‖ ≤ L * ‖x.1‖ := le_mul_of_one_le_left (norm_nonneg _) a
  have hx : ‖x‖ = |x.2| := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    apply max_eq_right
    by_contra! hh
    apply hn
    rw [Prod.norm_def,Real.norm_eq_abs,max_eq_left hh.le]
    exact h
  have l : 2*K*‖v‖ ≤ L * |J F p v| := (div_le_iff₀ hj).mp (le_max_right _ _)
  have g1 := H p ((x.1,0):State) v
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at g1
  have g2 := abs_sub (area F p ((x.1,0):State) v) (area F p x v)
  rw [area_vertical,abs_mul,← hx] at g2
  linarith [mul_le_mul_of_nonneg_right l (norm_nonneg x.1),
    mul_le_mul_of_nonneg_right (lt_of_not_ge hn).le hj.le]

lemma ready_exists (g : Geo F Φ) (pair : Opposite F Φ p v w σ)
    (tr : Transversal F Φ p v σ) (he : 0 < ε) :
    ∃ i : ℕ, Ready F Φ σ ε (i+1) p := by
  obtain ⟨κ,L,hk,hl,ha⟩ := vertical_alt g pair
  obtain ⟨K,hK,a,h⟩ := tr ε κ he hk
  obtain ⟨i,hi⟩ := exists_nat_gt (max L K)
  let B : ℝ := i+1
  have b : max L K ≤ B := by unfold B; linarith
  have l := (le_max_left L K).trans b
  have k := (le_max_right L K).trans b
  have hB := zero_lt_one.trans_le (hK.trans k)
  have H (x : State) : ‖x-p‖ ≤ B * ‖x.1-p.1‖ ∨ ShiftControl B ε F (Φ σ) p x a := by
    rcases ha (x-p) with ht|ht
    · exact Or.inl (ht.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _)))
    · exact Or.inr (h B k x ht)
  let y : State := p + (0,1)
  have hy : ¬ ‖y-p‖ ≤ B * ‖y.1-p.1‖ := by
    simp [y,Prod.norm_def]
  have C := (H y).resolve_left hy
  refine ⟨i,a,fun n => ?_,H⟩
  have h' := C.scale n 0 (Nat.zero_le n)
  rw [C.start,Nat.cast_zero,mul_zero,exp_zero,mul_one] at h'
  exact (inv_le_iff_one_le_mul₀ hB).mpr (by rwa [mul_comm])

lemma shift_track (g : Geo F Φ) {x y : State} {θ r δ L : ℝ}
    (tr : Holonomy.Tracks (Φ σ) r ε x y)
    (hL : 0 < L) (lip : ∀ a b, ‖Φ θ a - Φ θ b‖ ≤ L * ‖a-b‖) (h : L*r ≤ δ) :
    Holonomy.Tracks (Φ σ) δ ε (Φ θ x) (Φ θ y) := by
  intro n
  have H := (lip _ _).trans (mul_le_mul_of_nonneg_left (tr n) hL.le)
  rw [flow_it g,g.flow.action,g.flow.action,add_comm]
  rw [flow_it g,g.flow.action,g.flow.action,← mul_assoc] at H
  exact H.trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)

lemma reach_control (g : Geo F Φ) (dir : σ^2 = 1)
    (he : 0 < ε) (hb : 1 ≤ B) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ Controlled
      (fun x y => Ready F Φ σ ε B x ∧ Reach Φ σ ε r x y) C := by
  obtain ⟨δ,hd,A,ha,H⟩ := shift_estimate g hb he
  obtain ⟨L,hl,l⟩ := geodesic_unit_bounds g
  let r := min 1 (min (δ/2) (δ/L))
  have hr : 0 < r := by unfold r; positivity
  have h1 : r ≤ 1 := min_le_left _ _
  have h2 : r ≤ δ/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : L*r ≤ δ := (le_div_iff₀' hl).mp
    (le_trans (min_le_right _ _) (min_le_right _ _))
  have hb' := zero_lt_one.trans_le hb
  refine ⟨r,B+A*L,hr,by linarith [mul_pos ha hl],?_⟩
  rintro x y ⟨⟨a,_,ca⟩,s,hs,hy⟩ u z ⟨_,t,ht,hz⟩
  rcases ca u with low|good
  · rw [norm_sub_rev x,norm_sub_rev x.1]
    exact low.trans (mul_le_mul (le_add_of_nonneg_right (mul_pos ha hl).le)
      (le_max_left _ _) (norm_nonneg _) (by positivity))
  have c := (l (-s) (by rw [abs_neg]; exact hs.trans h1)).1
  have yy := shift_track g hy hl c h3
  have zz := shift_track g hz hl c h3
  rw [g.flow.action,neg_add_cancel,g.flow.start] at yy
  rw [g.flow.action] at zz
  have small : |-s+t| ≤ δ := by
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith
  have bound := (H σ dir x u _ _ a _ good small yy zz).trans
    (mul_le_mul_of_nonneg_left (c y z) ha.le)
  rw [← mul_assoc] at bound
  exact bound.trans (mul_le_mul (le_add_of_nonneg_left hb'.le)
    (le_max_right _ _) (norm_nonneg _) (by positivity))

local instance readyCircle : Fact (0 < 2*π) := ⟨by positivity⟩

lemma returns_ready [Fact (0 < side N)] (d : General.Symmetric F) (hk : 0 < k)
    (g : Geo F Φ) (dir : σ^2 = 1) :
    ∀ᵐ x ∂geoVolume F k N, x ∈ sectionOn F N →
      ReturnsReady F Φ σ x := by
  haveI : IsFiniteMeasure (geoVolume F k N) :=
    Dynamics.weighted_finite (General.density_cont d k N) (density_pos _ hk)
  let A (i j m : ℕ) := proj N '' (closedBall (0:State) m ∩ {q | Ready F Φ σ (width i) (j+1) q})
  have H (i j m : ℕ) : MeasurableSet (A i j m) :=
    ((compact_ready g dir (show 1 ≤ (j:ℝ)+1 by simp) (width i)
      (isCompact_closedBall (0:State) (m:ℝ))).image (proj_cont N)).measurableSet
  have r (i j m : ℕ) := Returns.frequency (g.preserves N k hk σ) (H i j m)
  have f (i j : ℕ) := ae_all_iff.mpr (r i j)
  have l (i : ℕ) := ae_all_iff.mpr (f i)
  filter_upwards [typical_control d hk g dir,ae_all_iff.mpr l] with x hx hret ho i
  obtain ⟨p,hp⟩ := proj_onto N x
  obtain ⟨v,w,_,pair,_,tr⟩ := hx ho p hp
  obtain ⟨j,hj⟩ := ready_exists g pair tr (width_pos i)
  obtain ⟨m,hm⟩ := exists_nat_gt ‖p‖
  have mem : x ∈ A i j m := ⟨p,⟨by simpa [mem_closedBall] using! hm.le,hj⟩,hp⟩
  obtain ⟨a,ha,hh⟩ := hret i j m mem
  refine ⟨j,fun T => ?_⟩
  obtain ⟨n,nt,hn⟩ := Returns.late_visit ha hh T
  rw [Returns.step_iterate (g.action N)] at hn
  obtain ⟨q,⟨_,hq⟩,e⟩ := hn
  exact ⟨n,nt,q,e,hq⟩

end Gases.Adaptive
