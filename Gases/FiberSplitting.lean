module

public import Gases.FiberFrame

@[expose] public section
/-! The stable, unstable and flow directions split the tangent bundle
along a lifted trajectory. The two transverse coefficients are Wronskian
ratios, with constant denominator. The center coefficient is contact. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric

variable {P F : ℝ → ℝ → ℝ} {e t σ : ℝ} {Φ : ℝ → State → State}

lemma opposite_area {p v w : State} (av : σ*quadratic F p v < 0)
    (aw : 0 < σ*quadratic F p w) : area F p v w ≠ 0 := by
  intro h
  have H := sub_eq_zero.mp (show J F p v * R F p w - J F p w * R F p v = 0 from h)
  have he : σ * quadratic F p v * (σ * quadratic F p w) =
      (σ * (J F p v * R F p w))^2 := by
    calc
      _ = σ^2 * (J F p v * R F p w) * (J F p w * R F p v) := by unfold quadratic; ring
      _ = _ := by rw [H]; ring
  exact (sq_nonneg _).not_gt (he ▸ mul_neg_of_neg_of_pos av aw)

def areaCoeff (F : ℝ → ℝ → ℝ) (p w : State) (D : ℝ) : State →L[ℝ] ℝ :=
  (R F p w / D) • jLin F p - (J F p w / D) • rLin F p

lemma areaCoeff_apply (F : ℝ → ℝ → ℝ) (p w : State) (D : ℝ) (x : State) :
    areaCoeff F p w D x = area F p x w / D := by
  change (R F p w / D) * J F p x - (J F p w / D) * R F p x = _
  unfold area
  ring

lemma J_flow (F : ℝ → ℝ → ℝ) (x : State) : J F x (vector F unitRate x) = 0 := by
  simp only [J,vector]
  ring

lemma R_flow (F : ℝ → ℝ → ℝ) (x : State) : R F x (vector F unitRate x) = 0 := by
  simp only [R,vector,turn,X,Y]
  ring

lemma split_transverse {p v w : State} (D : ℝ) (hD : D ≠ 0)
    (hd : area F p v w = D) (hv : contact F p v = 0) (hw : contact F p w = 0) (x : State) :
    (areaCoeff F p w D x) • v + (areaCoeff F p v (-D) x) • w +
      (contact F p x) • vector F unitRate p = x := by
  rw [areaCoeff_apply,areaCoeff_apply]
  subst D
  apply frame_ext (F := F) (x := p)
  · change contactLin F p _ = contactLin F p _
    simp only [map_add,map_smul,smul_eq_mul]
    simp only [show ∀ u, contactLin F p u = contact F p u from
      fun _ => rfl,hv,hw,transverse,mul_zero,add_zero,zero_add,mul_one]
  · change jLin F p _ = jLin F p _
    simp only [map_add,map_smul,smul_eq_mul]
    simp only [show ∀ u, jLin F p u = J F p u from
      fun _ => rfl,J_flow,mul_zero,add_zero]
    field_simp
    unfold area
    ring
  · change rLin F p _ = rLin F p _
    simp only [map_add,map_smul,smul_eq_mul]
    simp only [show ∀ u, rLin F p u = R F p u from
      fun _ => rfl,R_flow,mul_zero,add_zero]
    field_simp
    unfold area
    ring

lemma transport_vector (g : GeometricConclusions F Φ) (p : State) (s : ℝ) :
    fderiv ℝ (Φ s) p (vector F unitRate p) = vector F unitRate (Φ s p) := by
  have h : HasDerivAt (fun t => Φ t p) (vector F unitRate p) 0 := by
    simpa only [g.flow.start] using! g.flow.motion p 0
  have a := (g.flow.diff s (Φ 0 p)).hasFDerivAt.comp_hasDerivAt _ h
  have b := (g.flow.motion p (s+0)).scomp (0:ℝ) ((hasDerivAt_id' 0).const_add s)
  simp only [Function.comp_def,g.flow.action,g.flow.start] at a
  simpa only [Function.comp_def,one_smul,add_zero] using! a.unique b

lemma transport_next (g : GeometricConclusions F Φ) (p v : State) (σ : ℝ) (n : ℕ) :
    fderiv ℝ (Φ σ) (Φ (σ*n) p) (liftT Φ p v (σ*n)) =
      liftT Φ p v (σ*((n+1:ℕ):ℝ)) := by
  unfold liftT
  rw [←ContinuousLinearMap.comp_apply,←fderiv_comp p (g.flow.diff _ _) (g.flow.diff _ _)]
  rw [show Φ σ ∘ Φ (σ*n) = Φ (σ*((n+1:ℕ):ℝ)) from by
    funext x
    simp only [Function.comp_apply,g.flow.action,Nat.cast_add,Nat.cast_one]
    congr 1
    ring]

lemma split_constants (g : GeometricConclusions F Φ) (D : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧
      (∀ a b x, ‖(contact F a x) • vector F unitRate b‖ ≤ K * ‖x‖) ∧
      (∀ a w x, |areaCoeff F a w D x| ≤ K * ‖w‖ * ‖x‖) ∧
      (∀ a v x, |areaCoeff F a v (-D) x| ≤ K * ‖v‖ * ‖x‖) := by
  obtain ⟨C,hc,hc',ha⟩ := frame_functional_bound g
  obtain ⟨B,hb⟩ := g.periods.bounded g.field_smooth.continuous
  let K := max 1 (max (C*B) (C/|D|))
  have hz : C*B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hr : C/|D| ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have areaB (a w x : State) : |area F a x w|/|D| ≤ K * ‖w‖ * ‖x‖ := by
    refine (div_le_div_of_nonneg_right (ha a x w) (abs_nonneg D)).trans ?_
    rw [show C * ‖x‖ * ‖w‖ / |D| = C/|D| * ‖w‖ * ‖x‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) (norm_nonneg _)
  refine ⟨K,le_max_left _ _,fun a b x => ?_,fun a w x => ?_,fun a v x => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one hc
    refine (mul_le_mul (hc' a x) (hb b) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  · rw [areaCoeff_apply,abs_div]
    exact areaB _ _ _
  · rw [areaCoeff_apply,abs_div,abs_neg]
    exact areaB _ _ _

theorem linear_splitting (g : GeometricConclusions F Φ) (p v w : State) (σ : ℝ)
    (hv : contact F p v = 0) (hw : contact F p w = 0)
    (av : σ*quadratic F p v < 0) (aw : 0 < σ*quadratic F p w) :
    ∃ (P U Z : ℕ → ℕ → State →L[ℝ] State) (cs cu : ℕ → State → ℝ),
      (∀ n m x, P n m x = cs m x • liftT Φ p v (σ*n)) ∧
      (∀ n m x, U n m x = cu m x • liftT Φ p w (σ*n)) ∧
      (∀ n x, P n n x + U n n x + Z n n x = x) ∧
      (∀ (n m : ℕ) x, fderiv ℝ (Φ σ) (Φ (σ*n) p) (P n m x) = P (n+1) m x) ∧
      (∀ (n m : ℕ) x, fderiv ℝ (Φ σ) (Φ (σ*n) p) (U n m x) = U (n+1) m x) ∧
      (∀ (n m : ℕ) x, fderiv ℝ (Φ σ) (Φ (σ*n) p) (Z n m x) = Z (n+1) m x) ∧
      P 0 0 v = v ∧
      ∃ K : ℝ, 1 ≤ K ∧ (∀ n m x, ‖Z n m x‖ ≤ K * ‖x‖) ∧
        (∀ m x, |cs m x| ≤ K * ‖liftT Φ p w (σ*m)‖ * ‖x‖) ∧
        (∀ m x, |cu m x| ≤ K * ‖liftT Φ p v (σ*m)‖ * ‖x‖) := by
  let D := area F p v w
  have hd : D ≠ 0 := opposite_area av aw
  let q (m : ℕ) := Φ (σ*m) p
  let V (m : ℕ) := liftT Φ p v (σ*m)
  let W' (m : ℕ) := liftT Φ p w (σ*m)
  let S (m : ℕ) := areaCoeff F (q m) (W' m) D
  let U (m : ℕ) := areaCoeff F (q m) (V m) (-D)
  let Z (m : ℕ) := contactLin F (q m)
  refine ⟨fun n m => (S m).smulRight (V n),fun n m => (U m).smulRight (W' n),
    fun n m => (Z m).smulRight (vector F unitRate (q n)),
    fun m => S m,fun m => U m,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun n x => ?_,fun n m x => ?_,fun n m x => ?_,fun n m x => ?_,?_,?_⟩
  · exact split_transverse D hd (area_preserved g.smooth g.flow p v w (σ*n))
      ((g.invariant _ _ _).trans hv) ((g.invariant _ _ _).trans hw) x
  · change fderiv ℝ (Φ σ) (q n) (S m x • V n) = S m x • V (n+1)
    rw [map_smul,show fderiv ℝ (Φ σ) (q n) (V n) = V (n+1) from transport_next g p v σ n]
  · change fderiv ℝ (Φ σ) (q n) (U m x • W' n) = U m x • W' (n+1)
    rw [map_smul,show fderiv ℝ (Φ σ) (q n) (W' n) = W' (n+1) from transport_next g p w σ n]
  · change fderiv ℝ (Φ σ) (q n) (Z m x • vector F unitRate (q n)) =
      Z m x • vector F unitRate (q (n+1))
    have hq : Φ σ (q n) = q (n+1) := by
      unfold q
      rw [g.flow.action,Nat.cast_add,Nat.cast_one,show σ+σ*n=σ*(n+1) by ring]
    rw [map_smul,transport_vector g,hq]
  · change S 0 v • V 0 = v
    have eq : Φ 0 = id := funext g.flow.start
    simp only [S,V,q,W',Nat.cast_zero,mul_zero,liftT,eq,id_eq,fderiv_id,
      ContinuousLinearMap.id_apply,areaCoeff_apply]
    change (D / D) • v = v
    rw [div_self hd,one_smul]
  · obtain ⟨K,hk,hz,hs,hu⟩ := split_constants g D
    exact ⟨K,hk,fun n m x => hz (q m) (q n) x,
      fun m x => hs (q m) (W' m) x,fun m x => hu (q m) (V m) x⟩

end Gases.Surface
