module

public import Gases.FiberCrossing

@[expose] public section
/-! A short window of negative curvature puts the backward image of
the closed transverse cone strictly inside the open cone. The estimates
are uniform in the fixed frame at the center p, for both time directions. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter

variable {F P : ℝ → ℝ → ℝ} {e t : ℝ} {Φ : ℝ → State → State}
  {p x v : State} {d h ε α r : ℝ}

def coneSpeed (F : ℝ → ℝ → ℝ) (d : ℝ) (x v : State) :=
  √(-(d * quadratic F x v))

def coneControl (F : ℝ → ℝ → ℝ) (p : State) (d α : ℝ) (x v : State) : Prop :=
  α * ‖v‖ < |coord F p d v| ∧
  |coord F p (-d) v| < (1-α) * |coord F p d v| ∧
  α * ‖v‖ < coneSpeed F d x v ∧ α * coneSpeed F d x v < |coord F p d v|

structure Narrow (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p : State)
    (h α ε r : ℝ) : Prop where
  width : h ∈ Ioc 0 1
  margin : α ∈ Ioo 0 1
  tolerance : 0 < ε
  radius : 0 < r
  window : ∀ x ∈ closedBall p r, ∀ d : ℝ, d^2 = 1 → ∀ s ∈ Icc 0 h, orbitK F Φ x d s ≤ -h
  cone : ∀ x ∈ closedBall p r, ∀ v : State, v ≠ 0 → ∀ d : ℝ, d^2 = 1 →
    contact F x v = 0 → qtime F Φ x v d h ≤ 0 →
    coneControl F p d α x v ∧ |contact F p v| ≤ ε * |coord F p d v|

lemma negative_window (g : GeometricConclusions F Φ) (hp : p ∈ outside F) :
    ∃ h ∈ Ioc (0:ℝ) 1, ∀ x ∈ closedBall p h, ∀ d : ℝ, d^2 = 1 →
      ∀ s ∈ Icc 0 h, orbitK F Φ x d s ≤ -h := by
  let k := fun z : ℝ × State => asMap (gaussian F) (Φ z.1 z.2).1
  have hc : Continuous k := (gaussian_continuous g.smooth).comp g.flow.joint.fst
  have hp' : k (0,p) < 0 := by unfold k; rw [g.flow.start]; exact hp
  obtain ⟨r,hr,hk⟩ := Metric.eventually_nhds_iff.mp
    ((hc.continuousAt (x := (0,p))).eventually
      (gt_mem_nhds (show k (0,p) < -(-(k (0,p))/2) by linarith)))
  let h := min 1 (min (r/2) (-(k (0,p))/2))
  have pos : 0 < h := by unfold h; have := neg_pos.mpr hp'; positivity
  have hr' : h < r := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have he : h ≤ -(k (0,p))/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h,⟨pos,min_le_left _ _⟩,fun x hx d hd s hs => ?_⟩
  have e : dist (d*s,x) (0,p) < r := by
    rw [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,abs_mul,
      show |d| = 1 from by rcases sq_eq_one_iff.mp hd with e|e <;> simp [e],one_mul,
      abs_of_nonneg hs.1]
    exact (max_le hs.2 (mem_closedBall.mp hx)).trans_lt hr'
  exact (hk e).le.trans (neg_le_neg he)

lemma cone_strict (g : GeometricConclusions F Φ) (hp : p ∈ outside F) (hh : 0 < h)
    (dir : d^2 = 1) (hout : Φ (d*h) p ∈ outside F)
    (hv : v ≠ 0) (cv : contact F p v = 0) (q : qtime F Φ p v d h ≤ 0) :
    d * quadratic F p v < 0 := by
  rw [qtime_eq] at q
  rcases sq_eq_one_iff.mp dir with rfl|rfl
  · rw [one_mul,one_mul] at q
    rw [one_mul] at hout ⊢
    exact lt_of_not_ge (fun e => q.not_gt (g.strict p v hv cv e h hh hp hout))
  · rw [neg_one_mul,neg_one_mul,neg_nonpos] at q
    rw [neg_one_mul] at hout ⊢
    have H := g.flow.undo p v (-h)
    rw [neg_neg] at H
    have hn : liftT Φ p v (-h) ≠ 0 := by
      intro e
      unfold liftT at e
      rw [e,map_zero] at H
      exact hv H.symm
    have hx : Φ h (Φ (-h) p) = p := by rw [g.flow.action,add_neg_cancel,g.flow.start]
    have a := g.strict _ _ hn ((g.invariant _ _ _).trans cv) q h hh hout (hx.symm ▸ hp)
    rw [hx,show fderiv ℝ (Φ h) (Φ (-h) p) (liftT Φ p v (-h)) = v from H] at a
    exact neg_neg_of_pos a

lemma coneSpeed_cont (g : GeometricConclusions F Φ) (d : ℝ) :
    Continuous (fun z : State × State => coneSpeed F d z.1 z.2) :=
  continuous_sqrt.comp (continuous_const.mul g.frame.2).neg

lemma qtime_cont (g : GeometricConclusions F Φ) (dir : d^2 = 1) (hh : h ∈ Ioc 0 1) :
    Continuous (fun z : State × State => qtime F Φ z.1 z.2 d h) := by
  obtain ⟨K,hK,b⟩ := geodesic_unit_bounds g
  have hm : |d*h| ≤ 1 := by
    rcases sq_eq_one_iff.mp dir with rfl|rfl <;> simpa [abs_of_pos hh.1] using! hh.2
  have hl : LipschitzWith ⟨K,hK.le⟩ (fderiv ℝ (Φ (d*h))) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact (b _ hm).2.2 x y
  simp only [qtime_eq,liftT]
  exact continuous_const.mul (g.frame.2.comp
    (((g.flow.diff _).continuous.comp continuous_fst).prodMk
      ((hl.continuous.comp continuous_fst).clm_apply continuous_snd)))

lemma uniform_cone (g : GeometricConclusions F Φ) (hp : p ∈ outside F) (hh : h ∈ Ioc 0 1)
    (dir : d^2 = 1) (hout : Φ (d*h) p ∈ outside F) :
    ∀ᶠ z : ℝ × State in 𝓝 (0,p), ∀ v ∈ sphere (0:State) 1,
      contact F z.2 v = 0 → qtime F Φ z.2 v d h ≤ 0 → coneControl F p d z.1 z.2 v := by
  let C := (ℝ × State) × State
  let u := fun z : C => (z.1.2,z.2)
  have hc : Continuous u := continuous_fst.snd.prodMk continuous_snd
  let S := {z : C | contact F z.1.2 z.2 ≠ 0 ∨ 0 < qtime F Φ z.1.2 z.2 d h ∨
    coneControl F p d z.1.1 z.1.2 z.2}
  have o : IsOpen S := by
    have H := (coneSpeed_cont g d).comp hc
    have H₁ : Continuous (fun z : C => coneSpeed F d z.1.2 z.2) := H
    exact (isOpen_ne_fun (g.frame.1.comp hc) continuous_const).union
      ((isOpen_lt continuous_const ((qtime_cont g dir hh).comp hc)).union
        ((isOpen_lt (continuous_fst.fst.mul continuous_snd.norm)
          ((coord F p d).continuous.comp continuous_snd).abs).inter
          ((isOpen_lt ((coord F p (-d)).continuous.comp continuous_snd).abs
            ((continuous_const.sub continuous_fst.fst).mul
              ((coord F p d).continuous.comp continuous_snd).abs)).inter
            ((isOpen_lt (continuous_fst.fst.mul continuous_snd.norm) H₁).inter
              (isOpen_lt (continuous_fst.fst.mul H₁)
                ((coord F p d).continuous.comp continuous_snd).abs)))))
  have sub : {(0,p)} ×ˢ sphere (0:State) 1 ⊆ S := by
    rintro ⟨z,v⟩ ⟨hz,hv⟩
    have e : z = (0,p) := hz
    subst z
    by_cases c : contact F p v = 0
    · by_cases q : qtime F Φ p v d h ≤ 0
      · have hn : v ≠ 0 := norm_ne_zero_iff.mp ((show ‖v‖ = 1 by simpa using! hv).trans_ne one_ne_zero)
        have h₀ := cone_strict g hp hh.1 dir hout hn c q
        have h₁ : |coord F p (-d) v| < |coord F p d v| := by
          rw [←sq_lt_sq,coord_apply,coord_apply]
          unfold quadratic at h₀
          linarith
        have h₂ := (abs_nonneg _).trans_lt h₁
        have h₃ : 0 < coneSpeed F d p v := sqrt_pos.mpr (neg_pos.mpr h₀)
        exact .inr (.inr (by simpa only [coneControl,zero_mul,sub_zero,one_mul] using! (And.intro h₂ (And.intro h₁ (And.intro h₃ h₂)))))
      exact .inr (.inl (lt_of_not_ge q))
    exact .inl c
  obtain ⟨U,V,hU,_,hs,ht,H⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) o sub
  filter_upwards [hU.mem_nhds (hs (mem_singleton _))] with z hz v hv c q
  exact ((H (show (z,v) ∈ U ×ˢ V from ⟨hz,ht hv⟩)).resolve_left (not_not.mpr c)).resolve_left q.not_gt

lemma coneSpeed_smul (F : ℝ → ℝ → ℝ) (d : ℝ) (x v : State) (a : ℝ) :
    coneSpeed F d x (a • v) = |a| * coneSpeed F d x v := by
  have b : -(d * quadratic F x (a • v)) = a^2 * (-(d * quadratic F x v)) := by
    change -(d * (jLin F x _ * rLin F x _)) = a^2 * (-(d * (jLin F x _ * rLin F x _)))
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  rw [coneSpeed,coneSpeed,b,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

lemma coneControl_smul {a : ℝ} (ha : a ≠ 0) :
    coneControl F p d α x (a • v) ↔ coneControl F p d α x v := by
  have ap := abs_pos.mpr ha
  unfold coneControl
  simp only [map_smul,norm_smul,smul_eq_mul,abs_mul,Real.norm_eq_abs,coneSpeed_smul,
    mul_left_comm α |a|,mul_left_comm (1-α) |a|,mul_lt_mul_iff_right₀ ap]

lemma small_center (g : GeometricConclusions F Φ) (p : State) (he : 0 < ε) :
    ∀ᶠ x in 𝓝 p, ∀ v ∈ sphere (0:State) 1, contact F x v = 0 → |contact F p v| < ε := by
  let S := {z : State × State | contact F z.1 z.2 ≠ 0 ∨ |contact F p z.2| < ε}
  have o : IsOpen S := (isOpen_ne_fun g.frame.1 continuous_const).union
    (isOpen_lt ((contactLin F p).continuous.comp continuous_snd).abs continuous_const)
  have sub : {p} ×ˢ sphere (0:State) 1 ⊆ S := by
    rintro ⟨y,v⟩ ⟨hy,_⟩
    have e : y = p := hy
    subst y
    by_cases c : contact F p v = 0
    · exact .inr (by simpa only [c,abs_zero] using! he)
    · exact .inl c
  obtain ⟨U,V,hU,_,hs,ht,H⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) o sub
  filter_upwards [hU.mem_nhds (hs (mem_singleton _))] with x hx v hv c
  exact (H (show (x,v) ∈ U ×ˢ V from ⟨hx,ht hv⟩)).resolve_left (not_not.mpr c)

theorem narrow_around (g : GeometricConclusions F Φ) (hp : p ∈ outside F) :
    ∃ h α : ℝ, h ∈ Ioc 0 1 ∧ α ∈ Ioo 0 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, Narrow F Φ p h α ε r := by
  obtain ⟨h,hh,hw⟩ := negative_window g hp
  have H (d : ℝ) (hd : d^2 = 1) := uniform_cone g hp hh hd
    (show Φ (d*h) p ∈ outside F from
      (hw p (mem_closedBall_self hh.1.le) d hd h ⟨hh.1.le,le_rfl⟩).trans_lt (neg_neg_of_pos hh.1))
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp
    ((H 1 (by norm_num)).and (H (-1) (by norm_num)))
  let α := min (a/2) (1/2)
  have ap : 0 < α := by unfold α; positivity
  have am : α < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hb : α ∈ Ioo (0:ℝ) 1 := ⟨ap,(min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨h,α,hh,hb,fun ε he => ?_⟩
  obtain ⟨b,hb',hc⟩ := Metric.eventually_nhds_iff.mp (small_center g p (mul_pos he ap))
  let r := min h (min (a/2) (b/2))
  have hr : 0 < r := by unfold r; have := hh.1; positivity
  have ra : r < a := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ha)
  have rb : r < b := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hb')
  refine ⟨r,hh,hb,he,hr,fun x hx => hw x (closedBall_subset_closedBall
    (min_le_left _ _) hx),fun x hx v hv d hd cv qv => ?_⟩
  let c := ‖v‖⁻¹
  have cp : c ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hv)
  let u := c • v
  have hu : ‖u‖ = 1 := by simp [u,c,norm_smul,norm_ne_zero_iff.mpr hv]
  have hs : u ∈ sphere (0:State) 1 := by simpa using! hu
  have cu : contact F x u = 0 := by
    change contactLin F x (c • v) = 0
    rw [map_smul,show contactLin F x v = 0 from cv,smul_zero]
  have qu : qtime F Φ x u d h ≤ 0 := by
    have eq : qtime F Φ x u d h = c^2 * qtime F Φ x v d h := by
      simp only [u,qtime_eq,liftT,map_smul,quadratic,J,R,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [eq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) qv
  have h₀ : dist (α,x) (0,p) < a := by
    rw [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,abs_of_pos ap]
    exact max_lt am ((mem_closedBall.mp hx).trans_lt ra)
  have h₁ : coneControl F p d α x u := by
    rcases sq_eq_one_iff.mp hd with rfl|rfl
    · exact (ha' h₀).1 u hs cu qu
    · exact (ha' h₀).2 u hs cu qu
  refine ⟨(coneControl_smul cp).mp h₁,?_⟩
  have h₂ : α < |coord F p d u| := by simpa only [hu,mul_one] using! h₁.1
  have hh' := (hc ((mem_closedBall.mp hx).trans_lt rb) u hs cu).trans
    (mul_lt_mul_of_pos_left h₂ he)
  change |contactLin F p (c • v)| < ε * |coord F p d (c • v)| at hh'
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,mul_left_comm ε] at hh'
  exact ((mul_lt_mul_iff_right₀ (abs_pos.mpr cp)).mp hh').le

end Gases.Surface
