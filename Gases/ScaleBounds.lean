module

public import Gases.AreaScale
public import Gases.HolonomyFlow

@[expose] public section
/-! Estimates relative to the actual unstable scale. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ η : ℝ}
  {p v w : State}

lemma tangent_all (g : GeometricConclusions F Φ) (p x : State) (a b : ℝ) :
    fderiv ℝ (Φ (a-b)) (Φ b p) (liftT Φ p x b) = liftT Φ p x a := by
  unfold liftT
  rw [←ContinuousLinearMap.comp_apply,←fderiv_comp p (g.flow.diff _ _) (g.flow.diff _ _)]
  simp only [Function.comp_def,g.flow.action,sub_add_cancel]

lemma flow_it (g : GeometricConclusions F Φ) (σ : ℝ) (n : ℕ) :
    (Φ σ)^[n] = Φ (σ*n) := by
  induction n with
  | zero => simp [show Φ 0 = id from funext g.flow.start]
  | succ n ih =>
    funext x
    rw [Function.iterate_succ_apply',ih,g.flow.action,Nat.cast_succ,mul_add,mul_one,add_comm]

lemma scale_safe (pair : Opposite F Φ p v w σ) : v ≠ 0 ∧ w ≠ 0 := by
  constructor
  · intro a
    have H := pair.neg
    simp [a,quadratic,J] at H
  · intro a
    have H := pair.pos
    simp [a,quadratic,J] at H

structure ScaleBounds (S U : ℕ → ℝ) (η B : ℝ) : Prop where
  big : 1 ≤ B
  s : ∀ i, 0 < S i
  u : ∀ i, 0 < U i
  down : ∀ n j : ℕ, j ≤ n → S n * U j ≤ B * exp (η*j)
  ratio : ∀ n j : ℕ, j ≤ n → U j ≤ B * exp (η*j) * U n
  rise : ∀ j, U j ≤ B * U (j+1)

lemma lower_scale (g : GeometricConclusions F Φ) (pair : Opposite F Φ p v w σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, 1 ≤ B * sizeAt Φ p v σ n * sizeAt Φ p w σ n := by
  obtain ⟨K,hK,_,H⟩ := frame_functional_bound g
  have ha := abs_pos.mpr (opposite_area pair.neg pair.pos)
  have hk := zero_lt_one.trans_le hK
  refine ⟨K/|area F p v w|,by positivity,fun n => ?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ha,one_mul,
    ← area_preserved g.smooth g.flow p v w (σ*n)]
  exact H _ _ _

lemma ratio_estimate {S U : ℕ → ℝ} {A B η : ℝ} (ha : 0 < A)
    (hu : ∀ i, 0 < U i) (lo : ∀ n, 1 ≤ A*S n*U n)
    (up : ∀ n j : ℕ, j ≤ n → S n*U j ≤ B*exp (η*j)) :
    ∀ n j : ℕ, j ≤ n → U j ≤ A*B*exp (η*j)*U n := by
  intro n j jn
  calc
    _ ≤ U j * (A*S n*U n) := le_mul_of_one_le_right (hu _).le (lo n)
    _ = A * (S n*U j) * U n := by ring
    _ ≤ A * (B*exp (η*j)) * U n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (up n j jn) ha.le) (hu _).le
    _ = _ := by ring

lemma bound_scales (g : GeometricConclusions F Φ) (dir : σ^2 = 1)
    (pair : Opposite F Φ p v w σ)
    (he : 0 < η) {A B : ℝ} (ha : 0 < A) (cmp : Comparison F A)
    (hb : 0 < B) (est : VEstimates Φ p v w σ η B) :
    ∃ K : ℝ, ScaleBounds (sizeAt Φ p v σ) (sizeAt Φ p w σ) η K := by
  let M := B * A * |area F p v w|
  have down (n j : ℕ) (h : j ≤ n) :
      sizeAt Φ p v σ n * sizeAt Φ p w σ j ≤ M * exp (η*j) := by
    refine (size_product g pair ha cmp hb est n j h).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (sub_le_self _ ?_)) (by positivity))
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))
  obtain ⟨D,hd,lo⟩ := lower_scale g pair
  obtain ⟨C,hc,H⟩ := geodesic_unit_bounds g
  have ab : |-σ| ≤ 1 := by rw [abs_neg]; exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  obtain ⟨hv,hw⟩ := scale_safe pair
  have u := sizeAt_pos g p hw σ
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨1+M+D*M+C,by linarith [mul_nonneg hd.le hM],sizeAt_pos g p hv σ,u,?_,?_,?_⟩
  · intro n j h
    exact (down n j h).trans (mul_le_mul_of_nonneg_right
      (by linarith [mul_nonneg hd.le hM]) (exp_pos _).le)
  · intro n j h
    exact (ratio_estimate hd u lo down n j h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (exp_pos _).le) (u _).le)
  · intro j
    have h := tangent_all g p w (σ*j) (σ*((j+1:ℕ):ℝ))
    rw [show σ*j-σ*((j+1:ℕ):ℝ) = -σ by push_cast; ring] at h
    unfold sizeAt
    rw [← h]
    exact (ContinuousLinearMap.le_of_opNorm_le _ ((H (-σ) ab).2.1 _) _).trans
      (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hd.le hM]) (norm_nonneg _))

end Gases.Surface
