module

public import Gases.VectorBounds
public import Gases.FiberSplitting
public import Gases.PerronLinear

@[expose] public section
/-! A nonuniform exponential dichotomy along the lifted flow. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
variable {N : ℕ} {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ η k : ℝ}
  {p v w : State}
local instance dichCirc : Fact (0 < 2*π) := ⟨by positivity⟩

lemma from_vector (g : GeometricConclusions F Φ) (pair : Opposite F Φ p v w σ)
    (he : 0 < η) {B : ℝ} (hb : 0 < B) (est : VEstimates Φ p v w σ η B) :
    LinearInput Φ p v σ := by
  obtain ⟨P,U,Z,a,b,hp,hu,split,fp,fu,fz,pv,K,hk,sz,_⟩ :=
    linear_splitting g p v w σ pair.cv pair.cw pair.neg pair.pos
  have hK : 0 < K := lt_of_lt_of_le one_pos hk
  let Q := fun n m => U n m + Z n m
  have total (m : ℕ) (x : State) :
      ‖liftT Φ p (a m x • v + b m x • w) (σ*m)‖ ≤ (1+K) * ‖x‖ := by
    have H := split m x
    rw [hp,hu] at H
    rw [liftT,map_add,map_smul,map_smul]
    unfold liftT at H
    rw [eq_sub_of_add_eq H,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (sz m m x))
  refine ⟨η,B*(1+K)+K,P,Q,he,by positivity,pv,?_,fp,?_,?_,?_⟩
  · intro n x
    simp only [Q,ContinuousLinearMap.add_apply,← add_assoc,split]
  · intro n m x
    simp only [Q,unitDerivative,ContinuousLinearMap.add_apply,map_add,fu,fz]
  · intro n m mn x
    have H := ((est (a m x) (b m x)).1 n m mn).trans
      (mul_le_mul_of_nonneg_left (total m x) (by positivity))
    rw [liftT,map_smul] at H
    rw [hp,liftT]
    apply H.trans
    have HH : B*(1+K) ≤ B*(1+K)+K := le_add_of_nonneg_right hK.le
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right HH (exp_pos _).le) (norm_nonneg _))
    exact le_of_eq (by ring)
  · intro n m nm x
    have H := ((est (a m x) (b m x)).2 n m nm).trans
      (mul_le_mul_of_nonneg_left (total m x) (by positivity))
    rw [liftT,map_smul] at H
    have HZ := (sz n m x).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK.le
        (one_le_exp_iff.mpr (show 0 ≤ η*m by positivity))) (norm_nonneg x))
    simp only [Q,ContinuousLinearMap.add_apply,hu,liftT]
    apply (norm_add_le _ _).trans
    exact (add_le_add H HZ).trans_eq (by ring)

lemma has_vector_rates (d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (dir : σ^2 = 1) (pair : Opposite (metricLog P t e) Φ p v w σ)
    {h c : ℝ} {S : ℕ → Prop} (r : BG.Regular (orbitK (metricLog P t e) Φ p σ) h c S) :
    ∃ B, 0 < B ∧ VEstimates Φ p v w σ (c/12) B := by
  obtain ⟨A,hA,f⟩ := frame_comparison d
  obtain ⟨C,hC,bd⟩ := curvature_bound d
  obtain ⟨K,hK,est⟩ := r.estimates hC (bd Φ p σ)
  have ha : 0 < A := lt_of_lt_of_le one_pos hA
  exact ⟨A*√K,by positivity,vector_estimate g dir pair (ordered_all d g dir p) ha f hK est⟩

theorem dichotomy (d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (dir : σ^2 = 1) (hp : p ∈ outside (metricLog P t e))
    {h c : ℝ} {S : ℕ → Prop} (r : BG.Regular (orbitK (metricLog P t e) Φ p σ) h c S) :
    ∃ v w : State, ‖v‖ = 1 ∧ Opposite (metricLog P t e) Φ p v w σ ∧ LinearInput Φ p v σ := by
  obtain ⟨v,w,hv,pair⟩ := opposite_exists d g dir hp
  obtain ⟨B,hb,est⟩ := has_vector_rates d g dir pair r
  exact ⟨v,w,hv,pair,from_vector g pair (div_pos r.rate (by norm_num)) hb est⟩

theorem ae_dichotomy [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : GeometricConclusions (metricLog P t e) Φ) (dir : σ^2 = 1) :
    ∀ᵐ x ∂geoVolume (metricLog P t e) k N, x ∈ exterior (metricLog P t e) N →
      ∀ p : State, proj N p = x →
        ∃ v w : State, ‖v‖ = 1 ∧ Opposite (metricLog P t e) Φ p v w σ ∧ LinearInput Φ p v σ := by
  filter_upwards [typical_rates d hk g dir] with x hx ho p hp
  obtain ⟨h,c,S,r⟩ := hx ho p hp
  exact dichotomy d g dir ((g.preimage N p).mp (hp.symm ▸ ho)) r

end Gases.Surface
