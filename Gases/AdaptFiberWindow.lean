module

public import Gases.AdaptTaylor
public import Gases.AdaptCone
public import Gases.FiberSide

@[expose] public section
/-! An interval of negative gate values produces a narrow cone. The
curvature is bounded above by the gate, so the same interval gives a
uniform lower bound on expansion of the signed quadratic form. -/
noncomputable section
namespace Gases.Adaptive
open Surface Set Real Pole ODE Topology Metric Filter MeasureTheory
variable [Mask]
set_option linter.unusedSectionVars false

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p x v : State} {d h ε α r : ℝ}

structure Narrow (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p : State)
    (h α ε r : ℝ) : Prop where
  width : h ∈ Ioc 0 1
  margin : α ∈ Ioo 0 1
  tolerance : 0 < ε
  radius : 0 < r
  window : ∀ x ∈ closedBall p r, ∀ d : ℝ, d^2 = 1 → ∀ s ∈ Icc 0 h, orbitU F Φ x d s ≤ -h
  cone : ∀ x ∈ closedBall p r, ∀ v : State, v ≠ 0 → ∀ d : ℝ, d^2 = 1 →
    contact F x v = 0 → qtime F Φ x v d h ≤ 0 →
    coneControl F p d α x v ∧ |contact F p v| ≤ ε * |coord F p d v|

lemma negative_window (g : Geo F Φ) (hp : p ∈ zone F) :
    ∃ h ∈ Ioc (0:ℝ) 1, ∀ x ∈ closedBall p h, ∀ d : ℝ, d^2 = 1 →
      ∀ s ∈ Icc 0 h, orbitU F Φ x d s ≤ -h := by
  let k := fun z : ℝ × State => gate F (Φ z.1 z.2)
  have hc : Continuous k := g.continuous.comp g.flow.joint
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

lemma coneSpeed_cont (g : Geo F Φ) (d : ℝ) :
    Continuous (fun z : State × State => coneSpeed F d z.1 z.2) :=
  continuous_sqrt.comp (continuous_const.mul g.frame.2).neg

lemma qtime_cont (g : Geo F Φ) (dir : d^2 = 1) (hh : h ∈ Ioc 0 1) :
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

lemma uniform_cone (g : Geo F Φ) (hp : p ∈ zone F) (hh : h ∈ Ioc 0 1)
    (dir : d^2 = 1) (hout : Φ (d*h) p ∈ zone F) :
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

lemma small_center (g : Geo F Φ) (p : State) (he : 0 < ε) :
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

theorem narrow_around (g : Geo F Φ) (hp : p ∈ zone F) :
    ∃ h α : ℝ, h ∈ Ioc 0 1 ∧ α ∈ Ioo 0 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, Narrow F Φ p h α ε r := by
  obtain ⟨h,hh,hw⟩ := negative_window g hp
  have H (d : ℝ) (hd : d^2 = 1) := uniform_cone g hp hh hd
    (show Φ (d*h) p ∈ zone F from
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


section
variable {y w : State} {T : ℝ} {N : ℕ}

lemma continuous_jacobian (g : Geo F Φ) (t : ℝ) :
    Continuous (fderiv ℝ (Φ t)) := by
  obtain ⟨K,hK,b⟩ := geodesic_unit_bounds g
  have hc (s : ℝ) (hs : |s| ≤ 1) : Continuous (fderiv ℝ (Φ s)) := by
    have H : LipschitzWith ⟨K,hK.le⟩ (fderiv ℝ (Φ s)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,dist_eq_norm]
      exact (b _ hs).2.2 x y
    exact H.continuous
  let S := {s | Continuous (fderiv ℝ (Φ s))}
  have add (s u : ℝ) (hs : s ∈ S) (hu : dist u s < 1) : u ∈ S := by
    have e : fderiv ℝ (Φ u) = fun x =>
        (fderiv ℝ (Φ (u-s)) (Φ s x)).comp (fderiv ℝ (Φ s) x) := by
      funext x
      rw [←fderiv_comp x (g.flow.diff _ _) (g.flow.diff _ _)]
      simp only [Function.comp_def,g.flow.action,sub_add_cancel]
    change Continuous (fderiv ℝ (Φ u))
    rw [e]
    exact ((hc _ hu.le).comp (g.flow.diff _).continuous).clm_comp hs
  have cl : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp ?_,?_⟩
    · exact isOpen_iff.mpr (fun x hx =>
        ⟨1,zero_lt_one,fun y hy hy' => hx (add y x hy' (by rwa [dist_comm]))⟩)
    · exact isOpen_iff.mpr fun x hx => ⟨1,zero_lt_one,fun y => add x y hx⟩
  have eq := cl.eq_univ ⟨0,hc 0 (by simp)⟩
  exact show t ∈ S from eq.symm ▸ (mem_univ t)

lemma deck_transport (g : Geo F Φ) (hw : proj N w = 0) (s : ℝ)
    (x v : State) :
    let b := Φ (-s) x + w
    let u := liftT Φ x v (-s)
    Φ s b = x+w ∧ liftT Φ b u s = v := by
  have H (z : State) : Φ s (z+w) = Φ s z + w :=
    g.flow.period (v := w) (fun y => g.periods.compatible (by rw [proj_add N,hw,add_zero])) s z
  have hd : fderiv ℝ (Φ s) (Φ (-s) x + w) = fderiv ℝ (Φ s) (Φ (-s) x) := by
    rw [←fderiv_comp_add_right,show (fun z => Φ s (z+w)) = (fun z => Φ s z + w) from funext H]
    exact fderiv_add_const _
  simp only [H,g.flow.action,add_neg_cancel,g.flow.start,liftT,hd,true_and]
  simpa only [neg_neg] using! g.flow.undo x v (-s)

lemma Narrow.outside (a : Narrow F Φ p h α ε r) (g : Geo F Φ)
    (hx : x ∈ closedBall p r) : x ∈ zone F := by
  have H := (a.window x hx 1 (by norm_num) 0 ⟨le_rfl,a.width.1.le⟩).trans_lt
    (neg_neg_of_pos a.width.1)
  simp only [orbitU,mul_zero,g.flow.start] at H
  exact H

lemma Narrow.negative (a : Narrow F Φ p h α ε r) (hx : x ∈ closedBall p r)
    (hv : v ≠ 0) (dir : d^2 = 1) (cv : contact F x v = 0)
    (qv : qtime F Φ x v d h ≤ 0) : d*quadratic F x v < 0 := by
  have H := (a.cone x hx v hv d dir cv qv).1.2.2.1
  have e := (mul_pos a.margin.1 (norm_pos_iff.mpr hv)).trans H
  exact neg_pos.mp (sqrt_pos.mp e)

lemma Narrow.pull_vector (D : General.Symmetric F) (g : Geo F Φ)
    (a : Narrow F Φ p h α ε r) (dir : d^2 = 1) (ht : 1 ≤ T)
    (hw : proj N w = 0) (hy : y ∈ closedBall p r) (hv : v ≠ 0)
    (cv : contact F y v = 0)
    (qv : qtime F Φ y v d h ≤ 0)
    (hx : Φ (-(d*T)) y + w ∈ closedBall p r) :
    let x := Φ (-(d*T)) y + w
    let u := liftT Φ y v (-(d*T))
    u ≠ 0 ∧ contact F x u = 0 ∧ qtime F Φ x u d h ≤ 0 ∧
      exp (h*h) * coneSpeed F d y v ≤ coneSpeed F d x u := by
  let x := Φ (-(d*T)) y + w
  let u := liftT Φ y v (-(d*T))
  obtain ⟨step,du⟩ := deck_transport g hw (d*T) y v
  have hn : u ≠ 0 := by
    intro he
    change liftT Φ x u (d*T) = v at du
    rw [he,liftT,map_zero] at du
    exact hv du.symm
  have eq : proj N (y+w) = proj N y := by rw [proj_add,hw,add_zero]
  have frame := (g.equivariant v).compatible eq
  simp only [Prod.mk.injEq] at frame
  have H : contact F x u = 0 := by
    rw [←g.invariant x u (d*T),step,du,frame.1,cv]
  have kT : orbitU F Φ x d T < 0 := by
    have H := (g.preimage N y).mpr (a.outside g hy)
    rw [←eq,g.preimage] at H
    rw [orbitU,step]
    exact H
  have qT : qtime F Φ x u d T = d * quadratic F y v := by
    rw [qtime_eq,step,du,quadratic,quadratic,frame.2.1,frame.2.2]
  have hi := a.window x hx d dir
  have qh := (qtime_mono D g dir u (a.width.2.trans ht)
    ((hi h ⟨a.width.1.le,le_rfl⟩).trans_lt (neg_neg_of_pos a.width.1)) kT).trans_eq qT
  refine ⟨hn,H,qh.trans (a.negative hy hv dir cv qv).le,?_⟩
  have win := BG.interval_gain a.width.1.le a.width.1 a.width.2
    (actual_field g.smooth g.flow x u dir)
    (fun s hs => (lower F Φ x d s).trans (hi s hs)) (r := -(2*h))
    (by rw [abs_neg,abs_of_pos (mul_pos (by norm_num) a.width.1)])
  change exp (-(2*h)*(h-0)) * qtime F Φ x u d 0 ≤ qtime F Φ x u d h at win
  rw [qtime_zero g,sub_zero,show -(2*h)*h = -(2*(h*h)) by ring,Real.exp_neg,
    inv_mul_le_iff₀ (exp_pos _)] at win
  have E := win.trans (mul_le_mul_of_nonneg_left qh (exp_pos _).le)
  suffices exp (h*h) * coneSpeed F d y v ≤ coneSpeed F d x u from this
  rw [coneSpeed,coneSpeed,←sqrt_sq (exp_pos (h*h)).le,← Real.sqrt_mul (sq_nonneg _),←exp_sq]
  exact Real.sqrt_le_sqrt (by rw [mul_neg]; exact neg_le_neg E)


end

end Gases.Adaptive
