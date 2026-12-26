module

public import Gases.ScaleBounds

@[expose] public section
/-! Uniform first variation estimates relative to the expanding scale.
Both the flow direction and the transverse area are transported exactly. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ η : ℝ}
  {p v w : State}

lemma from_split (g : GeometricConclusions F Φ) (pair : Opposite F Φ p v w σ)
    (a b : ℝ) (x : State) :
    let V := liftT Φ p v b
    let W := liftT Φ p w b
    let D := area F p v w
    (areaCoeff F (Φ b p) W D x) • liftT Φ p v a +
      (areaCoeff F (Φ b p) V (-D) x) • liftT Φ p w a +
      contact F (Φ b p) x • vector F unitRate (Φ a p) =
      fderiv ℝ (Φ (a-b)) (Φ b p) x := by
  have H := split_transverse (area F p v w) (opposite_area pair.neg pair.pos)
    (area_preserved g.smooth g.flow p v w b)
    ((g.invariant p v b).trans pair.cv) ((g.invariant p w b).trans pair.cw) x
  have e := congrArg (fderiv ℝ (Φ (a-b)) (Φ b p)) H
  rwa [map_add,map_add,map_smul,map_smul,map_smul,transport_vector g,
    g.flow.action,sub_add_cancel,tangent_all g,tangent_all g] at e

lemma derivative_estimate (g : GeometricConclusions F Φ) (pair : Opposite F Φ p v w σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n j : ℕ,
      ‖fderiv ℝ (Φ (σ*n-σ*j)) (Φ (σ*j) p)‖ ≤
        K*sizeAt Φ p w σ j*sizeAt Φ p v σ n +
        K*sizeAt Φ p v σ j*sizeAt Φ p w σ n + K := by
  obtain ⟨K,hK,ha,hb,hc⟩ := split_constants g (area F p v w)
  have hk := zero_lt_one.trans_le hK
  refine ⟨K,hk,fun n j => ContinuousLinearMap.opNorm_le_bound _ (by unfold sizeAt; positivity) ?_⟩
  intro x
  rw [← from_split g pair]
  apply (norm_add_le _ _).trans
  rw [add_mul,add_mul]
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (ha _ _ _)
  · rw [norm_smul,Real.norm_eq_abs,mul_right_comm (K * sizeAt _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_right (hb _ _ _) (norm_nonneg _)
  · rw [norm_smul,Real.norm_eq_abs,mul_right_comm (K * sizeAt _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_right (hc _ _ _) (norm_nonneg _)

lemma grow_algebra {S U : ℕ → ℝ} {K B : ℝ} (he : 0 < η) (hk : 0 < K)
    (b : ScaleBounds S U η B) (n j : ℕ) (jn : j ≤ n) :
    (K*U j*S n + K*S j*U n + K)*U j ≤
      (K*B*B + K*B + K*B)*exp (2*η*j)*U n := by
  let z := exp (η*j)
  have hz : 1 ≤ z := one_le_exp_iff.mpr (by positivity)
  have hb := zero_lt_one.trans_le b.big
  have rz : U j ≤ B*z*U n := b.ratio n j jn
  have zz : z ≤ z*z := le_mul_of_one_le_left (zero_le_one.trans hz) hz
  have z0 := zero_lt_one.trans_le hz
  have A := mul_le_mul (b.down n j jn) rz (b.u j).le (mul_pos hb z0).le
  have D := (b.down j j le_rfl).trans (mul_le_mul_of_nonneg_left zz hb.le)
  have C := rz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left zz hb.le) (b.u n).le)
  rw [show 2*η*(j:ℝ) = η*j+η*j by ring,exp_add]
  change _ ≤ _ * (z*z) * _
  linarith only [mul_le_mul_of_nonneg_left A hk.le,
    mul_le_mul_of_nonneg_left D (mul_pos hk (b.u n)).le,
    mul_le_mul_of_nonneg_left C hk.le]

lemma normalised_growth (g : GeometricConclusions F Φ) (pair : Opposite F Φ p v w σ)
    (he : 0 < η) {B : ℝ} (b : ScaleBounds (sizeAt Φ p v σ) (sizeAt Φ p w σ) η B) :
    ∃ K : ℝ, 0 < K ∧ ∀ n j : ℕ, j ≤ n →
      ‖fderiv ℝ ((Φ σ)^[n-j]) ((Φ σ)^[j] p)‖ * sizeAt Φ p w σ j ≤
        K * exp (2*η*j) * sizeAt Φ p w σ n := by
  obtain ⟨K,hk,H⟩ := derivative_estimate g pair
  have hb := zero_lt_one.trans_le b.big
  refine ⟨K*B*B + K*B + K*B,by positivity,fun n j jn => ?_⟩
  rw [flow_it g,flow_it g,Nat.cast_sub jn,mul_sub]
  exact (mul_le_mul_of_nonneg_right (H n j) (b.u j).le).trans (grow_algebra he hk b n j jn)

end Gases.Surface
