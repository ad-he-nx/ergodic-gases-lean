module

public import Gases.ScaleGrowth

@[expose] public section
/-! Lower expansion estimates on vectors transverse to a weak stable
plane. The lower bound survives arbitrary changes of the flow component. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ η : ℝ}
  {p v w : State}

lemma shifted_area (g : GeometricConclusions F Φ) (p x v : State) (a s : ℝ) :
    area F (Φ a p) (liftT Φ p x a + s • vector F unitRate (Φ a p)) (liftT Φ p v a) =
      area F p x v := by
  rw [← area_preserved g.smooth g.flow p x v a]
  have hJ (q u : State) : J F q (u + s • vector F unitRate q) = J F q u := by
    change jLin F q _ = jLin F q _
    rw [map_add,map_smul,show jLin F q (vector F unitRate q) = 0 from J_flow _ _,
      smul_zero,add_zero]
  have hR (q u : State) : R F q (u + s • vector F unitRate q) = R F q u := by
    change rLin F q _ = rLin F q _
    rw [map_add,map_smul,show rLin F q (vector F unitRate q) = 0 from R_flow _ _,
      smul_zero,add_zero]
  rw [area,hJ,hR]
  rfl

lemma shifted_split (g : GeometricConclusions F Φ) (pair : Opposite F Φ p v w σ)
    (x : State) (a s : ℝ) :
    let z := liftT Φ p x a + s • vector F unitRate (Φ a p)
    let D := area F p v w
    (areaCoeff F p w D x) • liftT Φ p v a +
      (areaCoeff F p v (-D) x) • liftT Φ p w a =
      z - contact F (Φ a p) z • vector F unitRate (Φ a p) := by
  have H := from_split g pair a 0 x
  have e : Φ 0 = id := funext g.flow.start
  simp only [sub_zero,liftT,e,id_eq,fderiv_id,ContinuousLinearMap.id_apply] at H
  dsimp only
  have Q : contact F (Φ a p) (liftT Φ p x a + s • vector F unitRate (Φ a p)) =
      contact F p x + s := by
    change contactLin F _ _ = _
    rw [map_add,map_smul,show contactLin F (Φ a p) (vector F unitRate (Φ a p)) = 1
      from g.normal _,smul_eq_mul,mul_one]
    exact congrArg (· + s) (g.invariant p x a)
  rw [Q,add_smul,add_sub_add_right_eq_sub]
  exact eq_sub_of_add_eq H

lemma transverse_size (g : GeometricConclusions F Φ) (pair : Opposite F Φ p v w σ)
    {B : ℝ} (b : ScaleBounds (sizeAt Φ p v σ) (sizeAt Φ p w σ) η B)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : State, κ * ‖x‖ ≤ |area F p x v| →
      ∀ n : ℕ, ∀ s : ℝ, sizeAt Φ p w σ n * ‖x‖ ≤
        C * ‖liftT Φ p x (σ*n) + s • vector F unitRate (Φ (σ*n) p)‖ := by
  let D := area F p v w
  have hd : 0 < |D| := abs_pos.mpr (opposite_area pair.neg pair.pos)
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (scale_safe pair).2
  obtain ⟨K,hK,ha,hb,_⟩ := split_constants g D
  obtain ⟨M,hM,_,ma⟩ := frame_functional_bound g
  have km := zero_lt_one.trans_le hM
  have hk := zero_lt_one.trans_le hK
  have hB := zero_lt_one.trans_le b.big
  let L := M * (B / ‖w‖) / κ
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(1+K+K*B*L) * |D| / κ,by positivity,?_⟩
  intro x hx n s
  let y := Φ (σ*n) p
  let z := liftT Φ p x (σ*n) + s • vector F unitRate y
  let V := liftT Φ p v (σ*n)
  let W := liftT Φ p w (σ*n)
  have bound : ‖V‖ * ‖w‖ ≤ B := by
    have H := b.down n 0 (Nat.zero_le n)
    simpa only [size_zero g,Nat.cast_zero,mul_zero,exp_zero,mul_one] using! H
  have hz : ‖x‖ ≤ L * ‖z‖ := by
    have H := ma y z V
    rw [show area F y z V = area F p x v from shifted_area g _ _ _ _ _] at H
    unfold L
    rw [div_mul_eq_mul_div,le_div_iff₀ hκ]
    have aux := mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).mpr bound)
      (mul_nonneg km.le (norm_nonneg z))
    linarith
  let a := areaCoeff F p w D x
  let u := areaCoeff F p v (-D) x
  have hu : κ * ‖x‖ ≤ |u| * |D| := by
    unfold u
    rw [areaCoeff_apply,abs_div,abs_neg,div_mul_cancel₀ _ hd.ne']
    exact hx
  have h1 : ‖a • V‖ ≤ K*B*L*‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_right (hb p w x) (norm_nonneg V)
    apply h.trans
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul bound hz (norm_nonneg x) hB.le) hk.le
    linarith
  have h2 : ‖a • V + u • W‖ ≤ (1+K) * ‖z‖ := by
    have e : a • V + u • W = z - contact F y z • vector F unitRate y :=
      shifted_split g pair x (σ*n) s
    rw [e,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (ha _ _ _))
  have h3 : |u| * ‖W‖ ≤ (1+K+K*B*L) * ‖z‖ := by
    rw [← Real.norm_eq_abs,← norm_smul,add_mul]
    have h := norm_sub_le (a • V + u • W) (a • V)
    rw [add_sub_cancel_left] at h
    exact h.trans (add_le_add h2 h1)
  change ‖W‖ * ‖x‖ ≤ _ * ‖z‖
  rw [div_mul_eq_mul_div,le_div_iff₀ hκ]
  linarith only [mul_le_mul_of_nonneg_right hu (norm_nonneg W),
    mul_le_mul_of_nonneg_right h3 hd.le]

end Gases.Surface
