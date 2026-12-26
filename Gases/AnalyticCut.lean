module

public import Gases.AnalyticTraversal

@[expose] public section
/-! A complete crossing of an enlarged disk admits a central segment at its
own depth scale. The two remaining pieces have nonpositive curvature. -/
noncomputable section
attribute [local irreducible] Gases.Approx.geoLog
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface Trig Limit
open Cap (Path)
set_option maxHeartbeats 600000
variable {P F : Scalar} {p : Point} {q : Path} {t e ε δ a b m : ℝ} {j : Index} {n : ℕ}
    {J D : Curve}

lemma nondecr {f g : Curve} (hab : a ≤ b) (hd : ∀ τ ∈ Icc a b, HasDerivAt f (g τ) τ)
    (hp : ∀ τ ∈ Ioo a b, 0 ≤ g τ) : f a ≤ f b := by
  rcases hab.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨x,hx,H⟩ := BG.slope h hd
  rw [eq_div_iff (sub_pos.mpr h).ne'] at H
  exact sub_nonneg.mp (H ▸ mul_nonneg (hp x hx) (sub_pos.mpr h).le)

lemma nonpos_transfer {k : Curve} (hab : a ≤ b) (hk : ∀ τ ∈ Ioo a b, k τ ≤ 0)
    (hj : ∀ τ ∈ Icc a b, BG.Field k J D τ) : J a*D a ≤ J b*D b :=
  nondecr (f := fun z => J z * D z) (g := fun z => D z^2 - k z*J z^2) hab
    (fun z hz => BG.product_deriv (hj z hz))
    (fun z hz => sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (hk z hz) (sq_nonneg _)).trans (sq_nonneg _)))

lemma turning (d : Data P t e) (hu : size e ≤ 1) (u : ErrorControl P t e n ε)
    (hε : ε ≤ 1/100) (g : ∀ τ, Geodesic (geoLog P t e n) q τ)
    (hz : ∀ τ ∈ Icc a b, zone e j (locPath q τ))
    (hm : m ∈ Ioo a b) (hmin : IsMinOn (distanceSq e j q) (Icc a b) m) :
    momentum (geoLog P t e n) j q m = 0 ∧
    AntitoneOn (distanceSq e j q) (Icc a m) ∧ MonotoneOn (distanceSq e j q) (Icc m b) := by
  have ha := size_pos d
  let F := geoLog P t e n
  let M := momentum F j q
  have hmid : m ∈ Icc a b := Ioo_subset_Icc_self hm
  have hM : MonotoneOn M (Icc a b) := by
    intro x hx y hy hxy
    refine nondecr hxy (fun z _ => momentum_deriv (geoLog_reg u.properties) (g z) j) ?_
    intro z h
    exact le_trans (by positivity) (drift_range d hu u hε
      (hz z (Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self h)))).1
  have hzero : M m = 0 := by
    have H := (hmin.isLocalMin (Icc_mem_nhds hm.1 hm.2)).hasDerivAt_eq_zero
      (radial_deriv (g m) j (size e))
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp H).resolve_right ha.ne')).resolve_left
      (by positivity)
  refine ⟨hzero,?_,?_⟩
  · intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hl
    · exact le_rfl
    refine BG.decr hl (fun z _ => radial_deriv (g z) j (size e)) ?_
    intro z h
    have hmz : z ∈ Icc a b := ⟨hx.1.trans h.1.le,h.2.le.trans (hy.2.trans hm.2.le)⟩
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      ((hM hmz hmid (h.2.le.trans hy.2)).trans_eq hzero)) ha.le
  intro x hx y hy hxy
  refine nondecr hxy (fun z _ => radial_deriv (g z) j (size e)) ?_
  intro z h
  have hmz : z ∈ Icc a b := ⟨hm.1.le.trans (hx.1.trans h.1.le),h.2.le.trans hy.2⟩
  exact div_nonneg (mul_nonneg (by positivity)
    (hzero.symm.trans_le (hM hmid hmz (hx.1.trans h.1.le)))) ha.le


lemma full_crossing (d : Data P t e) (hu : size e ≤ 1) (u : ErrorControl P t e n ε)
    (he : 0 < ε) (hε : ε ≤ 1/100)
    (strict : ∀ s : Trial (size e) (offset e) (width e) ε, s.J 0*s.D 0 < s.J 1*s.D 1)
    (g : ∀ τ, Geodesic (geoLog P t e n) q τ) (hab : a < b)
    (hz : ∀ τ ∈ Icc a b, zone e j (locPath q τ))
    (hl : 1+width e ≤ distanceSq e j q a) (hr : 1+width e ≤ distanceSq e j q b)
    (hj : ∀ τ ∈ Icc a b, BG.Field (curvatureAlong (geoLog P t e n) q) J D τ) :
    J a*D a ≤ J b*D b := by
  let f := distanceSq e j q
  have hc : Continuous f := distanceSq_cont g e j
  have hw := width_pos (size_pos d)
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc.continuousOn
  have hneg (z : ℝ) (hz' : z ∈ Icc a b) (h : 1 ≤ f z) :
      curvatureAlong (geoLog P t e n) q z ≤ 0 :=
    le_of_not_gt (fun hp => h.not_gt ((zone_sign d hu u hε (hz z hz')).1.mp hp))
  rcases le_or_gt 1 (f m) with ge|lt
  · exact nonpos_transfer hab.le
      (fun z hz => hneg z (Ioo_subset_Icc_self hz) (ge.trans (hmin (Ioo_subset_Icc_self hz)))) hj
  change 1 + width e ≤ f a at hl
  change 1 + width e ≤ f b at hr
  have hmid : m ∈ Ioo a b :=
    ⟨hm.1.lt_of_ne (by rintro rfl; linarith),hm.2.lt_of_ne (by rintro rfl; linarith)⟩
  let δ := 1-f m
  have hδ : δ ∈ Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr lt,sub_le_self _ (rad_nn (size_pos d) j (locPath q m))⟩
  have hδ' : f m = 1-δ := by unfold δ; ring
  have hδw := mul_le_of_le_one_left hw.le hδ.2
  have hlow : 1 < 1+δ*width e := lt_add_of_pos_right _ (mul_pos hδ.1 hw)
  obtain ⟨h0,hleft,hright⟩ := turning d hu u hε g hz hmid hmin
  obtain ⟨l,hl',hl₁⟩ := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.mpr hm.1) (left_mem_Icc.mpr hm.1) hc.continuousOn
    (show 1+δ*width e ∈ Icc _ _ from ⟨(lt.trans hlow).le,by linarith⟩)
  obtain ⟨r,hr',hr₁⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr hm.2) (right_mem_Icc.mpr hm.2) hc.continuousOn
    (show 1+δ*width e ∈ Icc _ _ from ⟨(lt.trans hlow).le,by linarith⟩)
  have hlm := hl'.2.lt_of_ne (by rintro rfl; linarith)
  have hmr := hr'.1.lt_of_ne (by rintro rfl; linarith)
  have mid : Segment (geoLog P t e n) e j q l r δ := by
    refine ⟨hlm.trans hmr,hδ,?_,hl₁,hr₁,m,⟨hlm.le,hmr.le⟩,hδ',h0⟩
    intro x hx
    refine ⟨hδ'.symm.trans_le (hmin (Icc_subset_Icc hl'.1 hr'.2 hx)),?_⟩
    rcases le_total x m with h|h
    · exact (hleft hl' ⟨hl'.1.trans hx.1,h⟩ hx.1).trans_eq hl₁
    exact (hright ⟨h,hx.2.trans hr'.2⟩ hr' hx.2).trans_eq hr₁
  have mid' := scaled_transfer d hu u he hε strict g mid
    (fun z h => hj z (Icc_subset_Icc hl'.1 hr'.2 h))
  have left : J a*D a ≤ J l*D l := by
    have sub := Icc_subset_Icc (le_refl a) (hl'.2.trans hm.2)
    refine nonpos_transfer hl'.1 ?_ (fun z h => hj z (sub h))
    intro z h
    exact hneg z (sub (Ioo_subset_Icc_self h))
      ((hlow.le.trans_eq hl₁.symm).trans (hleft ⟨h.1.le,h.2.le.trans hl'.2⟩ hl' h.2.le))
  have right : J r*D r ≤ J b*D b := by
    have sub := Icc_subset_Icc (hm.1.trans hr'.1) (le_refl b)
    refine nonpos_transfer hr'.2 ?_ (fun z h => hj z (sub h))
    intro z h
    exact hneg z (sub (Ioo_subset_Icc_self h))
      ((hlow.le.trans_eq hr₁.symm).trans (hright hr' ⟨hr'.1.trans h.1.le,h.2.le⟩ h.1.le))
  exact left.trans (mid'.trans right)

end Gases.Approx.Grid

