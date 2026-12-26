module

public import Gases.AnalyticShape

@[expose] public section
/-! Strict product growth for the normalized limit. The limit need only be
differentiable in the interior of the closed time interval. -/
noncomputable section
namespace Gases.Approx.Limit.Exact
open Real Set Filter Topology BG
set_option maxHeartbeats 600000
variable {a C c : ℝ} (s : Exact a C c) {l r : ℝ}

lemma middle (hl : l ∈ Io) (hr : r ∈ Io) (hlt : l < r)
    (hwl : 0 ≤ s.w l) (hwr : 0 ≤ s.w r) : s.J l * s.D l ≤ s.J r * s.D r := by
  let E := closure {x : ℝ | 0 ≤ s.w x}
  have sub : Icc l r ⊆ Io := fun x hx => ⟨hl.1.trans_le hx.1,hx.2.trans_lt hr.2⟩
  have he (x : ℝ) (hx : x ∈ Icc l r ∩ E) : 0 ≤ s.w x := by
    have hc := (s.pos x (sub hx.1)).continuousAt
    by_contra! h
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx.2 _
      (hc.eventually (gt_mem_nhds h))
    exact (show s.w y < 0 from hy).not_ge hy'
  refine glue_closed (E := E) (Y := fun t => s.J t * s.D t)
    isClosed_closure hlt (subset_closure hwl) (subset_closure hwr) ?_ ?_
  · intro x hx
    have hn := s.k_nonpos (Ioo_subset_Icc_self (sub hx.1)) (he x hx)
    exact ⟨_,sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)).trans
      (sq_nonneg _)),product_deriv (s.field x (sub hx.1))⟩
  intro x hx y hy hxy gap
  have hw (z : ℝ) (hz : z ∈ Ioo x y) : s.w z < 0 :=
    not_le.mp (fun hn => gap z hz (subset_closure hn))
  have edge₁ : s.w x = 0 := by
    refine le_antisymm ?_ (he x hx)
    by_contra! h
    have hi := ((s.pos x (sub hx.1)).continuousAt.eventually (lt_mem_nhds h)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] x ≤ 𝓝 x)
    obtain ⟨z,hz,hz'⟩ := (hi.and (Ioo_mem_nhdsGT hxy)).exists
    exact (hw z hz').not_ge hz.le
  have edge₂ : s.w y = 0 := by
    refine le_antisymm ?_ (he y hy)
    by_contra! h
    have hi := ((s.pos y (sub hy.1)).continuousAt.eventually (lt_mem_nhds h)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[<] y ≤ 𝓝 y)
    obtain ⟨z,hz,hz'⟩ := (hi.and (Ioo_mem_nhdsLT hxy)).exists
    exact (hw z hz').not_ge hz.le
  exact (s.passage (sub hx.1) (sub hy.1) hxy edge₁ edge₂ hw).transfer
    (fun z hz => s.field z (sub (Icc_subset_Icc hx.1.1 hy.1.2 hz)))

private lemma slope_on (hl : l ∈ I) (hr : r ∈ I) (hlt : l < r) :
    ∃ z ∈ Ioo l r, s.D z ^ 2 - s.k z * s.J z ^ 2 =
      (s.J r*s.D r - s.J l*s.D l)/(r-l) := by
  have H := (s.cj.mul s.cd).mono (Icc_subset_Icc hl.1 hr.2)
  exact exists_hasDerivAt_eq_slope (fun t => s.J t*s.D t)
    (fun t => s.D t^2 - s.k t*s.J t^2) hlt H (fun z hz =>
      product_deriv (s.field z ⟨hl.1.trans_lt hz.1,hz.2.trans_le hr.2⟩))

lemma strict : s.J 0 * s.D 0 < s.J 1 * s.D 1 := by
  have h₀ : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  have f₁ : 𝓝[>] (0:ℝ) ≤ 𝓝[I] 0 := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  have f₂ : 𝓝[<] (1:ℝ) ≤ 𝓝[I] 1 := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
  have c₀ : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < s.w z :=
    ((s.cw 0 h₀).eventually (lt_mem_nhds (s.start.symm ▸ s.reach.1))).filter_mono f₁
  have c₁ : ∀ᶠ z : ℝ in 𝓝[<] 1, 0 < s.w z :=
    ((s.cw 1 h₁).eventually (lt_mem_nhds (s.finish.symm ▸ s.reach.1))).filter_mono f₂
  have hN : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < s.J z^2 + s.D z^2 :=
    ((((s.cj 0 h₀).pow 2).add ((s.cd 0 h₀).pow 2)).eventually
      (lt_mem_nhds (show 0 < s.J 0 ^ 2 + s.D 0 ^ 2 by rw [s.normal]; norm_num))).filter_mono f₁
  obtain ⟨l,hl,Hl⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (c₀.and (hN.and (Ioo_mem_nhdsGT zero_lt_one)))
  have ht := Hl (right_mem_Ioc.mpr hl)
  obtain ⟨r,hr,Hr⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (c₁.and (Ioo_mem_nhdsLT ht.2.2.2))
  have ht' := Hr (left_mem_Ico.mpr hr)
  have hl' : l ∈ Io := ht.2.2
  have hr' : r ∈ Io := ⟨hl.trans ht'.2.1,hr⟩
  have m := s.middle hl' hr' ht'.2.1 ht.1.le ht'.1.le
  have left : s.J 0*s.D 0 < s.J l*s.D l := by
    obtain ⟨z,hz,H⟩ := s.slope_on h₀ (Ioo_subset_Icc_self hl') hl
    have hz' := Hl (Ioo_subset_Ioc_self hz)
    have kn := s.k_neg (Ioo_subset_Icc_self hz'.2.2) hz'.1
    have hp : 0 < s.D z ^ 2 - s.k z * s.J z ^ 2 := by
      by_cases hj : s.J z = 0
      · simpa [hj] using! hz'.2.1
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos kn (sq_pos_of_ne_zero hj)).trans_le (sq_nonneg _))
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hl)).mp (H ▸ hp))
  have right : s.J r*s.D r ≤ s.J 1*s.D 1 := by
    obtain ⟨z,hz,H⟩ := s.slope_on (Ioo_subset_Icc_self hr') h₁ hr
    have hz' := Hr (Ioo_subset_Ico_self hz)
    have kn := s.k_neg ⟨hl.le.trans hz'.2.1.le,hz.2.le⟩ hz'.1
    rw [eq_div_iff (sub_pos.mpr hr).ne'] at H
    exact sub_nonneg.mp (H ▸ mul_nonneg (sub_nonneg.mpr
      ((mul_nonpos_of_nonpos_of_nonneg kn.le (sq_nonneg _)).trans (sq_nonneg _)))
      (sub_pos.mpr hr).le)
  exact left.trans_le (m.trans right)

end Gases.Approx.Limit.Exact

