module

public import Gases.AdaptCone
public import Gases.AdaptTaylor
public import Gases.AdaptFiberFrame
public import Gases.Dichotomy
public import Gases.MarkedEstimates

@[expose] public section
noncomputable section
namespace Gases.Adaptive
open Set Real Pole ODE Topology MeasureTheory Filter Surface Metric
open scoped ENNReal NNReal ContDiff
variable [Mask] {N : ℕ} {F : ℝ → ℝ → ℝ} {e t σ η k ε B h : ℝ}
  {p v w x y : State} {Φ : ℝ → State → State}

omit [Mask] in
theorem frame_comparison (d : General.Symmetric F) :
      ∃ K : ℝ, 1 ≤ K ∧ ∀ x v : State, contact F x v = 0 →
      ‖v‖^2 ≤ K * ((J F x v)^2 + (R F x v)^2) ∧
      (J F x v)^2 + (R F x v)^2 ≤ K * ‖v‖^2 := by
  obtain ⟨K,hk,h⟩ := frameSize_bounds (d.smooth) (frames d)
  refine ⟨K,hk,fun x v a => ?_⟩
  simpa only [frameSize,a,zero_pow (by decide : 2 ≠ 0),zero_add] using! h x v

lemma transport_vector (g : Geo F Φ) (p : State) (s : ℝ) :
    fderiv ℝ (Φ s) p (vector F unitRate p) = vector F unitRate (Φ s p) := by
  have h : HasDerivAt (fun t => Φ t p) (vector F unitRate p) 0 := by
    simpa only [g.flow.start] using! g.flow.motion p 0
  have a := (g.flow.diff s (Φ 0 p)).hasFDerivAt.comp_hasDerivAt _ h
  have b := (g.flow.motion p (s+0)).scomp (0:ℝ) ((hasDerivAt_id' 0).const_add s)
  simp only [Function.comp_def,g.flow.action,g.flow.start] at a
  simpa only [Function.comp_def,one_smul,add_zero] using! a.unique b

lemma transport_next (g : Geo F Φ) (p v : State) (σ : ℝ) (n : ℕ) :
    fderiv ℝ (Φ σ) (Φ (σ*n) p) (liftT Φ p v (σ*n)) =
      liftT Φ p v (σ*((n+1:ℕ):ℝ)) := by
  unfold liftT
  rw [←ContinuousLinearMap.comp_apply,←fderiv_comp p (g.flow.diff _ _) (g.flow.diff _ _)]
  rw [show Φ σ ∘ Φ (σ*n) = Φ (σ*((n+1:ℕ):ℝ)) from by
    funext x
    simp only [Function.comp_apply,g.flow.action,Nat.cast_add,Nat.cast_one]
    congr 1
    ring]

lemma split_constants (g : Geo F Φ) (D : ℝ) :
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

theorem linear_splitting (g : Geo F Φ) (p v w : State) (σ : ℝ)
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

lemma comparison_along (g : Geo F Φ) (dir : σ^2 = 1)
    {A : ℝ} (f : Comparison F A) (cv : contact F p v = 0) (s : ℝ) :
    let E := BG.sqNorm (transJ F Φ p v σ) (transD F Φ p v σ) s
    ‖liftT Φ p v (σ*s)‖^2 ≤ A*E ∧ E ≤ A*‖liftT Φ p v (σ*s)‖^2 := by
  simp only [BG.sqNorm,transD,transJ,mul_pow,dir,one_mul]
  exact f _ _ ((g.invariant p v _).trans cv)

lemma vector_estimate (g : Geo F Φ) (dir : σ^2 = 1)
    (pair : Opposite F Φ p v w σ)
    (ord : ∀ J D : ℝ → ℝ, (∀ s, BG.Field (orbitK F Φ p σ) J D s) →
      Marked.Ordered (orbitU F Φ p σ) J D)
    {A K : ℝ} (ha : 0 < A) (f : Comparison F A)
    (hk : 0 < K) (est : Marked.Estimates (orbitK F Φ p σ) (orbitU F Φ p σ) η K) :
    VEstimates Φ p v w σ η (A * √K) := by
  intro a b
  have eq := actual_field g.smooth g.flow p (a • v) dir
  have eq' := actual_field g.smooth g.flow p (b • w) dir
  have neg : Marked.Below (orbitU F Φ p σ) (transJ F Φ p (a • v) σ) (transD F Φ p (a • v) σ) := by
    intro s hs hi
    change qtime F Φ p (a • v) σ s ≤ 0
    rw [qtime_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (pair.stable s hs hi)
  have pos : Marked.Above (orbitU F Φ p σ) (transJ F Φ p (b • w) σ) (transD F Φ p (b • w) σ) := by
    intro s hs hi
    change 0 ≤ qtime F Φ p (b • w) σ s
    rw [qtime_scale]
    exact mul_nonneg (sq_nonneg _) (pair.other s hs hi)
  have both := est _ _ _ _ eq eq' neg pos (ord _ _ eq) (ord _ _ eq')
  rw [(trans_sum _ _ _ _ _ _).1,(trans_sum _ _ _ _ _ _).2] at both
  have cv := contact_scale_zero a pair.cv
  have cw := contact_scale_zero b pair.cw
  constructor
  · intro n m h
    exact frames_estimate ha hk (comparison_along g dir f cv n).1 (comparison_along g dir f (contact_add_zero cv cw) m).2 (both.1 n m h)
  · intro n m h
    exact frames_estimate ha hk (comparison_along g dir f cw n).1 (comparison_along g dir f (contact_add_zero cv cw) m).2 (both.2 n m h)

omit [Mask] in
lemma curvature_bound (d : General.Symmetric F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Φ : ℝ → State → State) (p : State) (σ s : ℝ),
      |1-orbitK F Φ p σ s| ≤ C := by
  obtain ⟨C,hC⟩ := (symmetric_deck d).bounded
    ((gaussian_continuous (d.smooth)).comp continuous_fst)
  refine ⟨1+C,by positivity,fun Φ p σ s => ?_⟩
  have H := hC (Φ (σ*s) p)
  rw [Real.norm_eq_abs] at H
  exact (abs_sub _ _).trans (add_le_add (by simp) H)

lemma from_vector (g : Geo F Φ) (pair : Opposite F Φ p v w σ)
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

lemma has_vector_rates (d : General.Symmetric F) (g : Geo F Φ)
    (dir : σ^2 = 1) (pair : Opposite F Φ p v w σ)
    {h c : ℝ} {S : ℕ → Prop} (r : Marked.Regular (orbitK F Φ p σ) (orbitU F Φ p σ) h c S) :
    ∃ B, 0 < B ∧ VEstimates Φ p v w σ (c/12) B := by
  obtain ⟨A,hA,f⟩ := frame_comparison d
  obtain ⟨C,hC,bd⟩ := curvature_bound d
  obtain ⟨K,hK,est⟩ := r.estimates hC (bd Φ p σ)
  have ha : 0 < A := lt_of_lt_of_le one_pos hA
  exact ⟨A*√K,by positivity,vector_estimate g dir pair (ordered_all d g dir p) ha f hK est⟩

theorem dichotomy (d : General.Symmetric F) (g : Geo F Φ)
    (dir : σ^2 = 1) (hp : p ∈ zone F)
    {h c : ℝ} {S : ℕ → Prop} (r : Marked.Regular (orbitK F Φ p σ) (orbitU F Φ p σ) h c S) :
    ∃ v w : State, ‖v‖ = 1 ∧ Opposite F Φ p v w σ ∧ LinearInput Φ p v σ := by
  obtain ⟨v,w,hv,pair⟩ := opposite_exists d g dir hp
  obtain ⟨B,hb,est⟩ := has_vector_rates d g dir pair r
  exact ⟨v,w,hv,pair,from_vector g pair (div_pos r.rate (by norm_num)) hb est⟩


end Gases.Adaptive
