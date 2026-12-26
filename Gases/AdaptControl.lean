module

public import Gases.AdaptSplit
public import Gases.AdaptRates
public import Gases.Control

@[expose] public section
noncomputable section
namespace Gases.Adaptive
open Set Real Pole ODE Topology MeasureTheory Filter Surface Metric
open scoped ENNReal NNReal ContDiff
variable [Mask] {N : ℕ} {F : ℝ → ℝ → ℝ} {e t σ η k ε B h : ℝ}
  {p v w x y : State} {Φ : ℝ → State → State}
variable {κ : ℝ}
lemma size_zero (g : Geo F Φ) (p v : State) (σ : ℝ) :
    sizeAt Φ p v σ 0 = ‖v‖ := by
  have e : Φ 0 = id := funext g.flow.start
  simp only [sizeAt,Nat.cast_zero,mul_zero,liftT,e,fderiv_id,ContinuousLinearMap.id_apply]

lemma sizeAt_pos (g : Geo F Φ) (p : State) (hv : v ≠ 0) (σ : ℝ) (n : ℕ) :
    0 < sizeAt Φ p v σ n := by
  apply norm_pos_iff.mpr
  intro h
  have e := g.flow.undo p v (σ*n)
  rw [show fderiv ℝ (Φ (σ*n)) p v = 0 from h,map_zero] at e
  exact hv e.symm

lemma size_product (g : Geo F Φ) (pair : Opposite F Φ p v w σ)
    {A B : ℝ} (ha : 0 < A) (cmp : Comparison F A)
    (hb : 0 < B) (est : VEstimates Φ p v w σ η B) (n j : ℕ) (hjn : j ≤ n) :
    sizeAt Φ p v σ n * sizeAt Φ p w σ j ≤
      B * A * |area F p v w| * exp (η*j - 3*η*((n:ℝ)-j)) := by
  obtain ⟨b,hb'⟩ := minimise_state ha cmp
    ((g.invariant p v (σ*j)).trans pair.cv) ((g.invariant p w (σ*j)).trans pair.cw)
  rw [area_preserved g.smooth g.flow] at hb'
  have H := (est 1 b).1 n j hjn
  rw [one_smul,liftT,liftT,map_add,map_smul] at H
  refine (mul_le_mul_of_nonneg_right H (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq (by ring)

lemma tangent_all (g : Geo F Φ) (p x : State) (a b : ℝ) :
    fderiv ℝ (Φ (a-b)) (Φ b p) (liftT Φ p x b) = liftT Φ p x a := by
  unfold liftT
  rw [←ContinuousLinearMap.comp_apply,←fderiv_comp p (g.flow.diff _ _) (g.flow.diff _ _)]
  simp only [Function.comp_def,g.flow.action,sub_add_cancel]

lemma flow_it (g : Geo F Φ) (σ : ℝ) (n : ℕ) :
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

lemma lower_scale (g : Geo F Φ) (pair : Opposite F Φ p v w σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, 1 ≤ B * sizeAt Φ p v σ n * sizeAt Φ p w σ n := by
  obtain ⟨K,hK,_,H⟩ := frame_functional_bound g
  have ha := abs_pos.mpr (opposite_area pair.neg pair.pos)
  have hk := zero_lt_one.trans_le hK
  refine ⟨K/|area F p v w|,by positivity,fun n => ?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ha,one_mul,
    ← area_preserved g.smooth g.flow p v w (σ*n)]
  exact H _ _ _

lemma bound_scales (g : Geo F Φ) (dir : σ^2 = 1)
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

lemma from_split (g : Geo F Φ) (pair : Opposite F Φ p v w σ)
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

lemma derivative_estimate (g : Geo F Φ) (pair : Opposite F Φ p v w σ) :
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

lemma normalised_growth (g : Geo F Φ) (pair : Opposite F Φ p v w σ)
    (he : 0 < η) {B : ℝ} (b : ScaleBounds (sizeAt Φ p v σ) (sizeAt Φ p w σ) η B) :
    ∃ K : ℝ, 0 < K ∧ ∀ n j : ℕ, j ≤ n →
      ‖fderiv ℝ ((Φ σ)^[n-j]) ((Φ σ)^[j] p)‖ * sizeAt Φ p w σ j ≤
        K * exp (2*η*j) * sizeAt Φ p w σ n := by
  obtain ⟨K,hk,H⟩ := derivative_estimate g pair
  have hb := zero_lt_one.trans_le b.big
  refine ⟨K*B*B + K*B + K*B,by positivity,fun n j jn => ?_⟩
  rw [flow_it g,flow_it g,Nat.cast_sub jn,mul_sub]
  exact (mul_le_mul_of_nonneg_right (H n j) (b.u j).le).trans (grow_algebra he hk b n j jn)

lemma shifted_area (g : Geo F Φ) (p x v : State) (a s : ℝ) :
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

lemma shifted_split (g : Geo F Φ) (pair : Opposite F Φ p v w σ)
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

lemma transverse_size (g : Geo F Φ) (pair : Opposite F Φ p v w σ)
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

lemma build_control (g : Geo F Φ) (pair : Opposite F Φ p v w σ)
    (he : 0 < η) {B : ℝ} (b : ScaleBounds (sizeAt Φ p v σ) (sizeAt Φ p w σ) η B)
    (hε : 2*η ≤ ε) (hκ : 0 < κ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ a : ℕ → ℝ, ∀ C : ℝ, K ≤ C →
      ∀ x : State, κ * ‖x-p‖ ≤ |area F p (x-p) v| → ShiftControl C ε F (Φ σ) p x a := by
  let U := sizeAt Φ p w σ
  have up : ∀ j, 0 < U j := b.u
  obtain ⟨G,hG,Gb⟩ := normalised_growth g pair he b
  obtain ⟨A,hA,Aa⟩ := transverse_size g pair b hκ
  let K := B + G + A / U 0
  have hB := b.big
  have h0 := up 0
  have i : 0 < A / U 0 := by positivity
  refine ⟨K,by unfold K; linarith,fun j => U j / U 0,?_⟩
  intro C hc x hx
  have c1 : B ≤ C := le_trans (by unfold K; linarith) hc
  have c2 : G ≤ C := le_trans (by unfold K; linarith) hc
  have c3 : A ≤ U 0 * C := (div_le_iff₀' h0).mp (le_trans (by unfold K; linarith) hc)
  have cp := zero_lt_one.trans_le (hB.trans c1)
  have mono {d a : ℝ} (ha : a ≤ C) (hd : d ≤ ε) (j : ℕ) :
      a * exp (d*j) ≤ C * exp (ε*j) :=
    mul_le_mul ha (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (by positivity)))
      (exp_pos _).le cp.le
  refine ⟨fun n => div_pos (up n) h0,div_self h0.ne',?_,?_,?_,?_⟩
  · intro n j jn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((b.ratio n j jn).trans
      (mul_le_mul_of_nonneg_right (mono c1 (by linarith : η ≤ ε) j) (up n).le)) h0.le
  · intro j
    rw [div_le_iff₀' cp,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((b.rise j).trans
      (mul_le_mul_of_nonneg_right c1 (up _).le)) h0.le
  · intro n j jn
    rw [le_div_iff₀ (div_pos (up j) h0),← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Gb n j jn).trans
      (mul_le_mul_of_nonneg_right (mono c2 hε j) (up n).le)) h0.le
  · intro n s
    rw [flow_it g,div_mul_eq_mul_div,div_le_iff₀ cp,div_le_iff₀ h0]
    apply (Aa _ hx n s).trans
    apply (mul_le_mul_of_nonneg_right c3 (norm_nonneg _)).trans_eq
    unfold liftT
    ac_rfl

lemma regular_control (d : General.Symmetric F) (g : Geo F Φ)
    (dir : σ^2 = 1) (pair : Opposite F Φ p v w σ)
    {h c : ℝ} {S : ℕ → Prop} (r : Marked.Regular (orbitK F Φ p σ) (orbitU F Φ p σ) h c S) :
    Transversal F Φ p v σ := by
  intro ε κ he hk
  let a := min c ε
  have ha : 0 < a := lt_min r.rate he
  obtain ⟨B,hb,est⟩ := has_vector_rates d g dir pair (Marked.shrink_rate r ha (min_le_left _ _))
  obtain ⟨D,hD,cmp⟩ := frame_comparison d
  have h := div_pos ha (by norm_num : (0:ℝ) < 12)
  obtain ⟨K,b⟩ := bound_scales g dir pair h (zero_lt_one.trans_le hD) cmp hb est
  exact build_control g pair h b (by linarith [show a ≤ ε from min_le_right _ _]) hk

local instance controlCirc : Fact (0 < 2*π) := ⟨by positivity⟩

theorem typical_control [Fact (0 < side N)] (d : General.Symmetric F) (hk : 0 < k)
    (g : Geo F Φ) (dir : σ^2 = 1) :
    ∀ᵐ x ∂geoVolume F k N, x ∈ sectionOn F N →
      ∀ p : State, proj N p = x →
        ∃ v w : State, ‖v‖ = 1 ∧ Opposite F Φ p v w σ ∧
          LinearInput Φ p v σ ∧ Transversal F Φ p v σ := by
  filter_upwards [typical_rates d hk g dir] with x hx ho p hp
  obtain ⟨h,c,S,r⟩ := hx ho p hp
  obtain ⟨v,w,hv,pair,inp⟩ := dichotomy d g dir ((g.preimage N p).mp (hp.symm ▸ ho)) r
  exact ⟨v,w,hv,pair,inp,regular_control d g dir pair r⟩


end Gases.Adaptive
