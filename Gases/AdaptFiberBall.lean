module

public import Gases.AdaptFiberIteration
public import Gases.AdaptFiberLocal
public import Gases.FiberBall

@[expose] public section
/-! Uniform crossings and bi-Lipschitz parametrizations on the selected open section. -/
noncomputable section
namespace Gases.Adaptive
open Surface Set Real Pole ODE Topology Metric Filter MeasureTheory
variable [Mask]
set_option linter.unusedSectionVars false

section
variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p : State} {d h ε α r b L j R₀ : ℝ} {γ V : ℝ → State}

namespace LongSide

variable (s : LongSide F Φ p d h r b L γ V)
include s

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

theorem projected (g : Geo F Φ) (a : Narrow F Φ p h α ε r)
    (dir : d^2 = 1) (hj : |j| = 1) (pos : 0 < j * coord F p d (V 0))
    (_hr : 0 < R₀) (hL : R₀ ≤ α*L) :
    ∃ Γ : ℝ → State, SideGraph F p d j (1-α) ε (α⁻¹) R₀ Γ ∧ Γ 0 = γ 0 ∧
      ∀ t ∈ Icc (0:ℝ) R₀, ∃ u ∈ Icc (0:ℝ) b, Γ t = γ u := by
  let B := j • coord F p d
  have Bv (t) (ht : t ∈ Icc (0:ℝ) b) : B (V t) = |coord F p d (V t)| := oriented s a dir hj pos t ht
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


end

section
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
    rw [LongSide.oriented s a dir hj hpos u hu]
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

theorem Tracks.shifted_leaf (s : Tracks Φ d b γ) (g : Geo F Φ)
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

theorem Tracks.on_leaf (s : Tracks Φ d b γ) (g : Geo F Φ)
    (N : ℕ) (dir : d^2 = 1) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) b)
    (hv : v ∈ Icc (0:ℝ) b) :
    Hopf.leaf (descend N Φ) d (proj N (γ u)) (proj N (γ v)) := by
  simpa only [g.flow.start] using! Tracks.shifted_leaf s g N dir hu hv 0


end

section
variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p : State} {d h ε α r b c L M κ : ℝ} {γ V δ W' : ℝ → State}

theorem ordered_cone_arc (g : Geo F Φ) (a : Narrow F Φ p h α ε r)
    (dir : d^2 = 1) (s : LongSide F Φ p d h r b L γ V) (t : LongSide F Φ p d h r c L δ W')
    (same : γ 0 = δ 0) (opp : V 0 = -W' 0) (pos : 0 < coord F p d (V 0))
    {R₀ : ℝ} (hr : 0 < R₀) (hL : R₀ ≤ α*L) :
    ∃ Γ : ℝ → State, ConeArc F p d (1-α) ε (α⁻¹) R₀ Γ ∧ Γ 0 = γ 0 ∧
      ∀ u, |u| ≤ R₀ → (∃ i ∈ Icc (0:ℝ) b, Γ u = γ i) ∨ ∃ i ∈ Icc (0:ℝ) c, Γ u = δ i := by
  obtain ⟨G,hG,eG,iG⟩ := LongSide.projected s g a dir (j:=1) (by simp) (by simpa using! pos) hr hL
  have neg : 0 < -1 * coord F p d (W' 0) := by rwa [opp,map_neg,←neg_one_mul] at pos
  obtain ⟨D,hD,eD,iD⟩ := LongSide.projected t g a dir (j:=-1) (by simp) neg hr hL
  refine ⟨joinSides G D,join_cone hG hD (by rw [eG,eD,same]) a.tolerance.le,
    by simp [joinSides,eG],fun u hu => ?_⟩
  unfold joinSides
  split
  · rename_i h
    exact .inl (iG u ⟨h,(abs_le.mp hu).2⟩)
  · rename_i h
    exact .inr (iD (-u) ⟨by linarith,neg_le.mp (abs_le.mp hu).1⟩)

theorem paired_cone_arc (g : Geo F Φ) (a : Narrow F Φ p h α ε r)
    (dir : d^2 = 1) (s : LongSide F Φ p d h r b L γ V) (t : LongSide F Φ p d h r c L δ W')
    (same : γ 0 = δ 0) (opp : V 0 = -W' 0) {R₀ : ℝ} (hr : 0 < R₀) (hL : R₀ ≤ α*L) :
    ∃ Γ : ℝ → State, ConeArc F p d (1-α) ε (α⁻¹) R₀ Γ ∧ Γ 0 = γ 0 ∧
      ∀ u, |u| ≤ R₀ → (∃ i ∈ Icc (0:ℝ) b, Γ u = γ i) ∨ ∃ i ∈ Icc (0:ℝ) c, Γ u = δ i := by
  have hz := left_mem_Icc.mpr s.stop.le
  have hn := (a.cone _ (s.image _ hz) _ (s.regular _ hz) d dir
    (s.contact_zero _ hz) (s.future _ hz)).1.1
  have h := abs_pos.mp ((mul_pos a.margin.1 (norm_pos_iff.mpr (s.regular _ hz))).trans hn)
  rcases h.lt_or_gt with h|h
  · rw [opp,map_neg,neg_lt_zero] at h
    obtain ⟨Γ,hΓ,e,i⟩ := ordered_cone_arc g a dir t s same.symm (by rw [opp,neg_neg]) h hr hL
    exact ⟨Γ,hΓ,e.trans same.symm,fun u hu => (i u hu).symm⟩
  exact ordered_cone_arc g a dir s t same opp h hr hL


end

section
variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p x y : State} {d h ε α r ρ : ℝ}

theorem crossing_neighborhood (g : Geo F Φ) (hp : p ∈ zone F) :
    ∃ h α ε r ρ : ℝ, Narrow F Φ p h α ε r ∧ 0 < ρ ∧ ρ ≤ r/2 ∧
      CrossingBall F Φ p h α ε r ρ := by
  obtain ⟨h,α,_,ha,narrow⟩ := narrow_around g hp
  have hk : 1-α ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ha.2.le,sub_lt_self _ ha.1⟩
  obtain ⟨ε,R,κ,K,he,hR,hk',_,cross⟩ := cone_crossing g p hk (inv_pos.mpr ha.1)
  obtain ⟨r,a⟩ := narrow ε he
  let L := α*(r/2)
  let s := min 1 (min R (α*L))
  have hs : 0 < s := lt_min zero_lt_one (lt_min hR (mul_pos ha.1
    (mul_pos ha.1 (half_pos a.radius))))
  have sr : s ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have sl : s ≤ α*L := (min_le_right _ _).trans (min_le_right _ _)
  let ρ := min (r/2) (κ*s)
  refine ⟨h,α,ε,r,ρ,a,lt_min (half_pos a.radius) (mul_pos hk' hs),min_le_left _ _,?_⟩
  intro b₁ b₂ c₁ c₂ γ₁ V₁ γ₂ V₂ δ₁ W₁ δ₂ W₂ hγ hδ A B AB e C D CD f
  obtain ⟨γ,hG,eG,iG⟩ := paired_cone_arc g a (by norm_num) A B AB e hs sl
  obtain ⟨δ,hD,eD,iD⟩ := paired_cone_arc g a (by norm_num) C D CD f hs sl
  have a₁ : ‖γ 0 - p‖ ≤ κ*s := by rw [eG,← dist_eq_norm]; exact (mem_closedBall.mp hγ).trans (min_le_right _ _)
  have a₂ : ‖δ 0 - p‖ ≤ κ*s := by rw [eD,← dist_eq_norm]; exact (mem_closedBall.mp hδ).trans (min_le_right _ _)
  obtain ⟨z,hz,hz'⟩ := (cross s hs sr γ δ hG hD a₁ a₂).exists_crossing
  obtain ⟨u,v,t⟩ := state_norm_le.mp hz
  exact ⟨z.2,t.trans (min_le_left _ _),γ z.1.1,δ z.1.2,hz',iG _ u,iD _ v⟩

lemma OnSides.shifted_leaf (g : Geo F Φ) (N : ℕ) (dir : d^2 = 1)
    {γ δ : ℝ → State} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (a : Tracks Φ d b γ) (B : Tracks Φ d c δ) (base : γ 0 = p) (base' : δ 0 = p)
    (h : OnSides γ δ b c x) (t : ℝ) :
    Hopf.leaf (descend N Φ) d (proj N p) (proj N (Φ t x)) := by
  rcases h with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · rw [←base]
    exact Tracks.shifted_leaf a g N dir (left_mem_Icc.mpr hb.le) hi t
  · rw [←base']
    exact Tracks.shifted_leaf B g N dir (left_mem_Icc.mpr hc.le) hi t

theorem CrossingBall.leaves (g : Geo F Φ) (N : ℕ)
    (H : CrossingBall F Φ p h α ε r ρ)
    (hx : x ∈ closedBall p ρ) (hy : y ∈ closedBall p ρ)
    (a : PushedPair F Φ p 1 h r (α*(r/2)) x)
    (b : PushedPair F Φ p (-1) h r (α*(r/2)) y) :
    ∃ z : State, Hopf.leaf (descend N Φ) 1 (proj N x) (proj N z) ∧
      Hopf.leaf (descend N Φ) (-1) (proj N y) (proj N z) := by
  obtain ⟨b₁,b₂,γ₁,V₁,γ₂,V₂,A,B,e,f,o,h₁,h₂⟩ := a
  obtain ⟨c₁,c₂,δ₁,W₁,δ₂,W₂,C,D,e',f',o',h₃,h₄⟩ := b
  obtain ⟨t,_,z,w,eq,sz,uw⟩ := H b₁ b₂ c₁ c₂ γ₁ V₁ γ₂ V₂ δ₁ W₁ δ₂ W₂
    (by rwa [e]) (by rwa [e']) A B (e.trans f.symm) o C D (e'.trans f'.symm) o'
  refine ⟨z,?_,?_⟩
  · simpa only [g.flow.start] using! OnSides.shifted_leaf g N (by norm_num) A.stop B.stop h₁ h₂ e f sz 0
  · rw [eq]
    exact OnSides.shifted_leaf g N (by norm_num) C.stop D.stop h₃ h₄ e' f' uw t


end

end Gases.Adaptive
