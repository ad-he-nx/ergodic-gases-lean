module

public import Gases.Geodesic

@[expose] public section
/-! The cone condition along arbitrary finite orbit segments. A closed-set
maximum argument glues the inequalities, without assuming finitely many
boundary intersections or excluding tangencies. -/
noncomputable section
namespace Gases.BG
open Filter Set Topology

variable {a b : ℝ} {Y k J D : ℝ → ℝ} {E : Set ℝ}

lemma grows_right {x d : ℝ} (hd : HasDerivAt Y d x) (h : 0 < d) :
    ∀ᶠ z in 𝓝[>] x, Y x < Y z := by
  have he := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually (lt_mem_nhds h)
  filter_upwards [he,self_mem_nhdsWithin] with z hz hzx
  change 0 < _root_.slope Y x z at hz
  rw [slope_def_field] at hz
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hzx)).mp hz)

theorem glue_closed (hE : IsClosed E) (hab : a < b) (ha : a ∈ E) (hb : b ∈ E)
    (diff : ∀ t ∈ Icc a b ∩ E, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt Y d t)
    (gaps : ∀ l ∈ Icc a b ∩ E, ∀ r ∈ Icc a b ∩ E, l < r →
      (∀ x ∈ Ioo l r, x ∉ E) → Y l ≤ Y r) : Y a ≤ Y b := by
  by_contra! h
  let c := (Y a - Y b)/(2*(b-a))
  have pos : 0 < c := div_pos (sub_pos.mpr h) (by linarith)
  let Z := fun x => Y x + c*x
  have step : ∀ t ∈ Icc a b ∩ E, ∃ d : ℝ, 0 < d ∧ HasDerivAt Z d t := by
    intro t ht
    obtain ⟨d,h₁,h₂⟩ := diff t ht
    exact ⟨_,add_pos_of_nonneg_of_pos h₁ (mul_pos pos one_pos),
      h₂.add ((hasDerivAt_id' t).const_mul c)⟩
  have ma : a ∈ Icc a b ∩ E := ⟨⟨le_rfl,hab.le⟩,ha⟩
  obtain ⟨l,hl,maxl⟩ := (isCompact_Icc.inter_right hE).exists_isMaxOn ⟨a,ma⟩
    (f := Z) (fun x hx => (step x hx).choose_spec.2.continuousAt.continuousWithinAt)
  have lb : l < b := by
    refine lt_of_le_of_ne hl.1.2 ?_
    intro e
    have H := maxl ma
    have eq : c * (2*(b-a)) = Y a - Y b := div_mul_cancel₀ _ (by linarith)
    change Y a + c*a ≤ Y l + c*l at H
    rw [e] at H
    linarith
  obtain ⟨d,h₁,h₂⟩ := step l hl
  obtain ⟨w,hw,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((grows_right h₂ h₁).and (Ioo_mem_nhdsGT lb))
  have lw : l < w := hw
  have wb := (hh (right_mem_Ioc.mpr lw)).2.2
  have mb : b ∈ Icc w b ∩ E := ⟨⟨wb.le,le_rfl⟩,hb⟩
  obtain ⟨r,hr,minr⟩ := (isCompact_Icc.inter_right hE).exists_isMinOn ⟨b,mb⟩ continuousOn_id
  have lr := lw.trans_le hr.1.1
  have mr : r ∈ Icc a b ∩ E := ⟨⟨hl.1.1.trans lr.le,hr.1.2⟩,hr.2⟩
  have gap : ∀ x ∈ Ioo l r, x ∉ E := by
    intro x hx ex
    rcases le_total x w with hle | hge
    · exact (hh ⟨hx.1,hle⟩).1.not_ge
        (maxl ⟨⟨hl.1.1.trans hx.1.le,hx.2.le.trans hr.1.2⟩,ex⟩)
    · exact hx.2.not_ge (minr ⟨⟨hge,hx.2.le.trans hr.1.2⟩,ex⟩)
  exact (add_lt_add_of_le_of_lt (gaps l hl r mr lr gap) (mul_lt_mul_of_pos_left lr pos)).not_ge
    (maxl mr)

lemma product_deriv {x : ℝ} (hj : Field k J D x) :
    HasDerivAt (fun z => J z * D z) (D x ^ 2 - k x * J x ^ 2) x := by
  convert! hj.1.fun_mul hj.2 using 1
  ring

/-- Each component of strictly positive curvature on this segment is an
arc in the disk (8) with its stated coordinate equations. -/
def CapSegments (k : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ l ∈ Icc a b, ∀ r ∈ Icc a b, l < r → k l ≤ 0 → k r ≤ 0 →
    (∀ x ∈ Ioo l r, 0 < k x) →
    ∃ (q : Cap.Path) (σ C : ℝ), q.Arc σ C l r ∧ ∀ t ∈ Icc l r, k t = q.k σ C t

theorem cone_nondecreasing (hab : a < b) (hk : Continuous k) (ha : k a ≤ 0) (hb : k b ≤ 0)
    (caps : CapSegments k a b) (hj : ∀ t ∈ Icc a b, Field k J D t) :
    J a * D a ≤ J b * D b := by
  apply glue_closed (Y := fun t => J t*D t) (isClosed_le hk (continuous_const (y := 0))) hab ha hb
  · intro t ht
    exact ⟨_,sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg ht.2 (sq_nonneg _)).trans
      (sq_nonneg _)),product_deriv (hj t ht.1)⟩
  · intro l hl r hr h gap
    obtain ⟨q,σ,C,arc,eq⟩ := caps l hl.1 r hr.1 h hl.2 hr.2 (fun t ht => not_le.mp (gap t ht))
    apply Cap.Path.cone_transfer arc
    intro t ht
    have f := hj t (Icc_subset_Icc hl.1.1 hr.1.2 ht)
    unfold Field at f ⊢
    rw [← eq t ht]
    exact f

/-- Strict cone entry on every exterior-to-exterior segment, the scalar
condition (ii') in the proof of Burns–Gerber Theorem 1.1. -/
theorem strict_cone (hab : a < b) (hk : Continuous k) (ha : k a < 0) (hb : k b < 0)
    (caps : CapSegments k a b) (hj : ∀ t ∈ Icc a b, Field k J D t)
    (hn : J a ≠ 0 ∨ D a ≠ 0) (hin : 0 ≤ J a * D a) : 0 < J b * D b := by
  have hd : 0 < D a ^ 2 - k a * J a ^ 2 := by
    rcases hn with h | h
    · exact sub_pos.mpr ((mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero h)).trans_le (sq_nonneg _))
    · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)).trans_lt
        (sq_pos_of_ne_zero h))
  have up := grows_right (product_deriv (hj a ⟨le_rfl,hab.le⟩)) hd
  have neg : ∀ᶠ t in 𝓝[>] a, k t < 0 :=
    (hk.continuousAt.continuousWithinAt).eventually (gt_mem_nhds ha)
  obtain ⟨c,hc,hc',ac,cb⟩ := (up.and (neg.and (Ioo_mem_nhdsGT hab))).exists
  have sub := Icc_subset_Icc ac.le (le_refl b)
  exact (hin.trans_lt hc).trans_le (cone_nondecreasing cb hk hc'.le hb.le
    (fun l hl r hr => caps l (sub hl) r (sub hr)) (fun t ht => hj t (sub ht)))

end Gases.BG
