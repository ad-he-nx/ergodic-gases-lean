module

public import Gases.AdaptCovers
public import Gases.AdaptSplit
public import Gases.StableAC
public import Gases.UnstableAC

@[expose] public section
noncomputable section
namespace Gases.Adaptive
open Set Real Pole ODE Topology MeasureTheory Filter Surface Metric
open scoped ENNReal NNReal ContDiff
variable [Mask] {N : ℕ} {F : ℝ → ℝ → ℝ} {e t σ η k ε B h : ℝ}
  {p v w x y : State} {Φ : ℝ → State → State}
open AC NullProjection Function
variable {γ V : ℝ → State} {s r b L : ℝ} {G : Set (Bundle N)}
lemma sweep_rank (g : Geo F Φ) (hd : HasDerivAt γ v s) (hv : v ≠ 0)
    (ht : contact F (γ s) v = 0) (t : ℝ) :
    DifferentiableAt ℝ (arcSweep Φ γ) (s,t) ∧
    Injective (fderiv ℝ (arcSweep Φ γ) (s,t)) := by
  let p := (s,t)
  let f := arcSweep Φ γ
  have H : DifferentiableAt ℝ f p :=
    (g.flow.joint_diff g.field_smooth.continuous _).comp p
      (differentiableAt_snd.prodMk (hd.differentiableAt.comp p differentiableAt_fst))
  let M := fderiv ℝ f p
  have H₁ : M (1,0) = fderiv ℝ (Φ t) (γ s) v := by
    have a : HasDerivAt (fun r => Φ t (γ r)) (M (1,0)) s :=
      H.hasFDerivAt.comp_hasDerivAt (l := f) (l' := M) (f := fun x => (x,t)) s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
    exact a.unique ((g.flow.diff t (γ s)).hasFDerivAt.comp_hasDerivAt s hd)
  have H₂ : M (0,1) = fderiv ℝ (Φ t) (γ s) (vector F unitRate (γ s)) := by
    have b : HasDerivAt (fun r => Φ r (γ s)) (M (0,1)) t :=
      H.hasFDerivAt.comp_hasDerivAt (l := f) (l' := M) (f := fun x => (s,x)) t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
    rw [transport_vector g]
    exact b.unique (g.flow.motion (γ s) t)
  refine ⟨H,?_⟩
  intro x y he
  let z := x-y
  have E : M z = 0 := by
    change M x = M y at he
    rw [show z = x-y from rfl,map_sub,he,sub_self]
  rw [columns M z,H₁,H₂,← map_smul,← map_smul,← map_add] at E
  have E' := g.flow.undo (γ s) (z.1 • v + z.2 • vector F unitRate (γ s)) t
  rw [E,map_zero] at E'
  have K := congrArg (contactLin F (γ s)) E'
  rw [map_zero,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at K
  change (0:ℝ) = z.1 * contact F (γ s) v + z.2 * contact F (γ s)
    (vector F unitRate (γ s)) at K
  rw [ht,g.normal,mul_zero,zero_add,mul_one] at K
  rw [← K,zero_smul,add_zero] at E'
  exact sub_eq_zero.mp (show z = 0 from Prod.ext
    ((smul_eq_zero.mp E'.symm).resolve_right hv) K.symm)

theorem arc_null (g : Geo F Φ) {A : Set State} {γ : ℝ → State} {D : Set ℝ}
    (h : ∀ s ∈ D, ∃ v, HasDerivAt γ v s ∧ v ≠ 0 ∧ contact F (γ s) v = 0 ∧
      ∃ r : ℝ, 0 < r ∧ ∀ t, |t| ≤ r → Φ t (γ s) ∈ A)
    (ha : DropsNull A) : volume D = 0 := by
  let S := {z : Plane | z.1 ∈ D ∧ arcSweep Φ γ z ∈ A}
  have rank (z : Plane) (hz : z ∈ S) :
      DifferentiableAt ℝ (arcSweep Φ γ) z ∧ Injective (fderiv ℝ (arcSweep Φ γ) z) := by
    obtain ⟨v,hd,hv,ht,_⟩ := h z.1 hz.1
    exact sweep_rank g hd hv ht z.2
  have H := null_domain (fun z hz => (rank z hz).1) (fun z hz => (rank z hz).2)
    (ha.mono (by rintro _ ⟨z,hz,rfl⟩; exact hz.2))
  rw [Measure.volume_eq_prod] at H
  rw [measure_eq_zero_iff_ae_notMem] at H ⊢
  filter_upwards [Measure.ae_ae_of_ae_prod H] with s hs
  intro hd
  obtain ⟨_,_,_,_,r,hr,hq⟩ := h s hd
  have hn : volume (Icc (-r) r) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hs] with t ht using fun hst => ht ⟨hd,hq t (abs_le.mpr hst)⟩
  rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at hn
  linarith

lemma transfer_contact (g : Geo F Φ) {y v : State} (hw : proj N w = 0)
    (hv : v ≠ 0) (hc : contact F y v = 0) (a : ℝ) :
    liftT Φ y v a ≠ 0 ∧ contact F (Φ a y + w) (liftT Φ y v a) = 0 := by
  constructor
  · intro hn
    have H := g.flow.undo y v a
    rw [show fderiv ℝ (Φ a) y v = 0 from hn,map_zero] at H
    exact hv H.symm
  · have eq : proj N (Φ a y + w) = proj N (Φ a y) := by rw [proj_add,hw,add_zero]
    exact (congrArg Prod.fst ((g.equivariant (liftT Φ y v a)).compatible eq)).trans
      ((g.invariant y v a).trans hc)

lemma parameter_null (g : Geo F Φ)
    (side : LongSide F Φ p σ h r b L γ V) (n : ℕ) (hw : proj N w = 0)
    {A : Set State} (ha : DropsNull A) :
    volume {s ∈ Icc 0 b | ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| ≤ d →
      Φ t (transfer Φ σ n w (γ s)) ∈ A} = 0 := by
  apply arc_null (γ := fun s => transfer Φ σ n w (γ s)) g _ ha
  rintro s ⟨hs,d,hd,H⟩
  have a := transfer_contact g hw (side.regular s hs) (side.contact_zero s hs) (σ*n)
  refine ⟨_,?_,a.1,a.2,d,hd,H⟩
  exact (((g.flow.diff (σ*n) (γ s)).hasFDerivAt.comp_hasDerivAt s
    (side.deriv s hs)).add_const w)

lemma iter_lip (g : Geo F Φ) (dir : σ^2 = 1) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y, ‖Φ (σ*n) x - Φ (σ*n) y‖ ≤ C * ‖x-y‖ := by
  obtain ⟨D,hd,M⟩ := geodesic_unit_bounds g
  induction n with
  | zero =>
    exact ⟨1,le_rfl,fun x y => by simp [g.flow.start]⟩
  | succ n ih =>
    obtain ⟨C,hC,H⟩ := ih
    refine ⟨max 1 (D*C),le_max_left _ _,fun x y => ?_⟩
    rw [Nat.cast_succ,mul_add,mul_one,add_comm,← g.flow.action,← g.flow.action]
    apply ((M σ (signed_unit_abs dir).le).1 _ _).trans
    apply (mul_le_mul_of_nonneg_left (H x y) hd.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

lemma time_lip (g : Geo F Φ) (a : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y, ‖Φ a x - Φ a y‖ ≤ C * ‖x-y‖ := by
  let n := ⌊|a|⌋₊
  obtain ⟨σ,dir,E⟩ : ∃ σ : ℝ, σ^2=1 ∧ a=σ*|a| := by
    rcases le_total 0 a with ha|ha
    · exact ⟨1,by norm_num,by rw [abs_of_nonneg ha,one_mul]⟩
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos ha]; ring⟩
  have hσ : |a - σ*n| ≤ 1 := by
    rw [show a-σ*n = σ*(|a|-n) by linarith,abs_mul,signed_unit_abs dir,one_mul,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (abs_nonneg _)))]
    linarith [show |a| < (n:ℝ)+1 from Nat.lt_floor_add_one _]
  obtain ⟨C,_,H⟩ := iter_lip g dir n
  obtain ⟨D,hd,M⟩ := geodesic_unit_bounds g
  refine ⟨max 1 (D*C),le_max_left _ _,fun x y => ?_⟩
  have m := (M (a-σ*n) hσ).1 (Φ (σ*n) x) (Φ (σ*n) y)
  rw [g.flow.action,g.flow.action,sub_add_cancel] at m
  apply (m.trans (mul_le_mul_of_nonneg_left (H x y) hd.le)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

local instance stCirc : Fact (0 < 2*π) := ⟨by positivity⟩

lemma side_null_of_cover (g : Geo F Φ)
    (hi : ∀ s x, descend N Φ s x ∈ G ↔ x ∈ G)
    {R : ℕ → ℕ → Relation}
    (side : LongSide F Φ p σ h r b L γ V) (ht : Tracks Φ σ b γ)
    (hc : Covers Φ σ N R (fun i j x => DropsNull (badSheet G (R i j) x)) (proj N (γ 0))) :
    volume {s ∈ Icc 0 b | proj N (γ s) ∉ G} = 0 := by
  let A (i j n : ℕ) (w : Surface.lattice N) :=
    badSheet G (R i j) (transfer Φ σ n w (γ 0))
  have ok (i j n : ℕ) (w : Surface.lattice N) :
      ∀ᵐ s ∂volume, DropsNull (A i j n w) → s ∈ Icc 0 b →
        ¬ ∃ d : ℝ, 0 < d ∧ ∀ u : ℝ, |u| ≤ d →
          Φ u (transfer Φ σ n w (γ s)) ∈ A i j n w := by
    by_cases h : DropsNull (A i j n w)
    · filter_upwards [Hopf.null_iff_out.mp (parameter_null g side n w.property h)]
        with s hs _ hs' ex
      exact hs ⟨hs',ex⟩
    exact Eventually.of_forall fun _ h' => (h h').elim
  have K (i j n) := ae_all_iff.mpr (ok i j n)
  have J (i j) := ae_all_iff.mpr (K i j)
  have I (i) := ae_all_iff.mpr (J i)
  rw [Hopf.null_iff_out]
  filter_upwards [ae_all_iff.mpr I] with s hs
  rintro ⟨hb,hbad⟩
  obtain ⟨i,j,n,w,d,hd,ha,H⟩ := hc (γ 0) rfl (γ s) (follows_of_tracks ht hb)
  refine hs i j n w ha hb ⟨d,hd,fun u hu => ⟨?_,H u hu⟩⟩
  rw [← proj_flow g.periods g.flow.toCompleteFlow,hi,transfer,proj_add,
    show proj N (w : State) = 0 from w.property,add_zero,
    ← proj_flow g.periods g.flow.toCompleteFlow,hi]
  exact hbad

theorem stable_sides (g : Geo F Φ) {G : Set (Bundle N)}
    (covering : HasCover F Φ 1 k N) (hz : spaceVol {p | proj N p ∉ G} = 0)
    (hi : ∀ s x, descend N Φ s x ∈ G ↔ x ∈ G) :
    ∀ᵐ x ∂geoVolume F k N, x ∈ sectionOn F N →
      ∀ p h r b L γ V, LongSide F Φ p 1 h r b L γ V →
        Tracks Φ 1 b γ → proj N (γ 0) = x → volume {s ∈ Icc 0 b | proj N (γ s) ∉ G} = 0 := by
  obtain ⟨R,H,cover⟩ := covering
  let A := fun i j x => DropsNull (badSheet G (R i j) x)
  have ha (i j : ℕ) : ∀ᵐ x ∂spaceVol, A i j x := by
    obtain ⟨C,hC,h⟩ := H i j
    exact sheets_null hC h hz
  filter_upwards [cover A ha] with x hx ho p h r b L γ V side ht he
  apply side_null_of_cover g hi side ht (R := R)
  rw [he]
  exact hx ho

private lemma translateFlow (g : Geo F Φ) {w : State} (hw : proj N w = 0)
    (s : ℝ) (x : State) : Φ s (x+w) = Φ s x + w :=
  g.flow.period (v := w) (fun y => g.periods.compatible (by rw [proj_add N,hw,add_zero])) s x

theorem avoids (g : Geo F Φ) (cov : HasCover F Φ σ k N)
    (γ : ℝ → State) (D : Set ℝ) (hd : volume D = 0)
    (hl : ∃ K : ℝ, 0<K ∧ ∀ u ∈ D, ∀ v ∈ D, ‖γ u-γ v‖ ≤ K*|u-v|) :
    ∀ᵐ x ∂geoVolume F k N, x ∈ sectionOn F N → ∀ p : State, proj N p = x →
      ∀ y, Follows Φ σ p y → ∀ s ∈ D, ∀ t : ℝ, Φ t y ≠ γ s := by
  obtain ⟨R,H,full⟩ := cov
  obtain ⟨K,hk,lk⟩ := hl
  let I := ℕ × Surface.lattice N × ℚ
  let Y (m : I) (s : ℝ) := Φ (σ*m.1-(m.2.2:ℝ)) (γ s) + m.2.1.val
  let A (i j : ℕ) (u : State) := ∀ m : I, ∀ s ∈ D, ¬ R i j u (Y m s)
  have f (i j : ℕ) : ∀ᵐ u ∂spaceVol, A i j u := by
    obtain ⟨C,hc,l⟩ := H i j
    apply ae_all_iff.mpr
    intro m
    obtain ⟨L,hl,h⟩ := time_lip g (σ*m.1-(m.2.2:ℝ))
    apply curve_null (γ := Y m) hc l hd (le_max_left 1 (L*K))
    intro s hs t ht
    unfold Y
    rw [add_sub_add_right_eq_sub]
    apply (h _ _).trans
    apply (mul_le_mul_of_nonneg_left (lk s hs t ht) (zero_le_one.trans hl)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  filter_upwards [full A f] with x hx ho p hp y hy s hs t ht
  obtain ⟨i,j,n,w,r,hr,good,reach⟩ := hx ho p hp y hy
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t-r < t+r by linarith)
  have h := reach (t-q) (abs_le.mpr ⟨by linarith,by linarith⟩)
  apply good (n,w,q) s hs
  change R i j _ (Φ (σ*n-(q:ℝ)) (γ s) + w.val)
  rw [← ht,g.flow.action]
  simp only [transfer,translateFlow g w.property,g.flow.action] at h
  rwa [show σ*n - (q:ℝ) + t = t-q + σ*n by ring]


end Gases.Adaptive
