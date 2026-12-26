module

public import Gases.TorusCone
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
/-! The measurable Hopf argument. A countable sequence of increasing
times and compact approximation replace the use of time averages. -/
noncomputable section
namespace Gases.Hopf
open MeasureTheory Set Real Topology Filter Dynamics Surface
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} {Φ : ℝ → X → X} {A : Set X}

/-- An exactly invariant representative of a set invariant modulo null
sets. Taking almost every real time avoids uncountable intersections. -/
def core (Φ : ℝ → X → X) (A : Set X) :=
  {x | ∀ᵐ t ∂(volume : Measure ℝ), Φ t x ∈ A}

lemma core_meas (h : TorusAction Φ) (ha : MeasurableSet A) : MeasurableSet (core Φ A) := by
  have H := measurable_measure_prodMk_right (μ := (volume : Measure ℝ))
    ((h.joint.measurable ha).compl)
  simp only [core,ae_iff]
  exact H (measurableSet_singleton 0)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma core_invariant (h : TorusAction Φ) (A : Set X) (s : ℝ) (x : X) :
    Φ s x ∈ core Φ A ↔ x ∈ core Φ A := by
  have f (r : ℝ) (z : X) (hz : z ∈ core Φ A) : Φ r z ∈ core Φ A := by
    filter_upwards [(measurePreserving_add_right volume r).quasiMeasurePreserving.ae hz]
      with t ht
    rw [h.action]
    exact ht
  exact ⟨fun hx => by simpa only [h.action,neg_add_cancel,h.start] using! f (-s) _ hx,f s x⟩

lemma core_ae [IsFiniteMeasure μ] (h : TorusAction Φ) (ha : MeasurableSet A)
    (hi : ∀ t, ∀ᵐ x ∂μ, Φ t x ∈ A ↔ x ∈ A) :
    ∀ᵐ x ∂μ, x ∈ core Φ A ↔ x ∈ A := by
  have hm : MeasurableSet {z : ℝ × X | Φ z.1 z.2 ∈ A ↔ z.2 ∈ A} := by
    simp_rw [iff_iff_implies_and_implies,imp_iff_not_or]
    exact ((h.joint.measurable ha).compl.union (measurable_snd ha)).inter
      ((measurable_snd ha).compl.union (h.joint.measurable ha))
  have a := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := μ) (p := fun t x => Φ t x ∈ A ↔ x ∈ A) hm).mp
    (Eventually.of_forall hi)
  filter_upwards [a] with x hx
  constructor
  · intro hm
    obtain ⟨r,hr,hq⟩ := (hx.and hm).exists
    exact hr.mp hq
  · exact fun hm => hx.mono (fun _ hs => hs.mpr hm)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma separation {U V : Set X} (hu : IsCompact U) (hv : IsCompact V)
    (hd : ∀ x ∈ U, ∀ y ∈ V, x ≠ y) : ∃ δ > (0:ℝ), ∀ x ∈ U, ∀ y ∈ V, δ ≤ dist x y := by
  rcases U.eq_empty_or_nonempty with h|a
  · exact ⟨1,one_pos,by simp [h]⟩
  rcases V.eq_empty_or_nonempty with h|b
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,H⟩ := (hu.prod hv).exists_isMinOn (a.prod b)
    (continuous_fst.dist continuous_snd).continuousOn
  exact ⟨_,dist_pos.mpr (hd x hx y hy),fun u h₁ v h₂ => @H (u,v) ⟨h₁,h₂⟩⟩

/-- Weak stable and unstable relations, allowing a fixed time offset.
The convergence rate can depend on the pair. -/
def leaf (Φ : ℝ → X → X) (d : ℝ) (x y : X) :=
  ∃ (s c : ℝ), 0 < c ∧ ∀ᶠ t : ℝ in atTop, dist (Φ (s+d*t) x) (Φ (d*t) y) ≤ exp (-(c*t))

variable [CompactSpace X] [IsFiniteMeasure μ]

lemma closed_approx (ha : MeasurableSet A) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ K : ℕ → Set X, (∀ n, K n ⊆ A ∧ IsCompact (K n)) ∧
      ∀ n : ℕ, μ (A \ K n) ≤ (2:ℝ≥0∞)⁻¹ ^ n := by
  have h (n : ℕ) := ha.exists_isClosed_diff_lt (measure_ne_top μ A)
    (by simp : (2:ℝ≥0∞)⁻¹ ^ n ≠ 0)
  choose K a b c using h
  exact ⟨K,fun n => ⟨a n,(b n).isCompact⟩,fun n => (c n).le⟩

omit [SecondCountableTopology X] [CompactSpace X] [IsFiniteMeasure μ] in
lemma hit_compact (hp : Preserves μ Φ) (hi : ∀ s x, Φ s x ∈ A ↔ x ∈ A)
    (ha : MeasurableSet A) {K : ℕ → Set X} (hc : ∀ n, K n ⊆ A ∧ IsCompact (K n))
    (hb : ∀ n : ℕ, μ (A \ K n) ≤ (2:ℝ≥0∞)⁻¹ ^ n) (T : ℕ → ℝ) :
    ∀ᵐ x ∂μ, x ∈ A → ∀ᶠ n in atTop, Φ (T n) x ∈ K n := by
  have a (n : ℕ) : μ (Φ (T n) ⁻¹' (A \ K n)) ≤ (2:ℝ≥0∞)⁻¹ ^ n := by
    rw [(hp _).measure_preimage (ha.diff (hc n).2.measurableSet).nullMeasurableSet]
    exact hb n
  have he := ae_eventually_notMem (ne_top_of_le_ne_top
    (ENNReal.tsum_geometric_two.trans_ne (by simp)) (ENNReal.tsum_le_tsum a))
  filter_upwards [he] with x hx
  intro h
  filter_upwards [hx] with n hn
  exact of_not_not fun hn' => hn ⟨(hi _ _).mpr h,hn'⟩

lemma ordered_hopf (h : TorusAction Φ) (hp : Preserves μ Φ) (ha : MeasurableSet A)
    (hi : ∀ s x, Φ s x ∈ A ↔ x ∈ A) (d : ℝ) :
    ∃ G : Set X, (∀ᵐ x ∂μ, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, leaf Φ d x y → x ∈ A → y ∈ A := by
  obtain ⟨K,hK,bK⟩ := closed_approx ha μ
  obtain ⟨L,hL,bL⟩ := closed_approx ha.compl μ
  have sep (n : ℕ) : ∃ δ > (0:ℝ), ∀ s ∈ Icc (-(n:ℝ)) n, ∀ x ∈ K n, ∀ y ∈ L n,
      δ ≤ dist (Φ s x) y := by
    obtain ⟨δ,p,H⟩ := separation ((isCompact_Icc.prod (hK n).2).image h.joint) (hL n).2
      (U := (fun z : ℝ × X => Φ z.1 z.2) '' (Icc (-(n:ℝ)) n ×ˢ K n))
      (by rintro _ ⟨⟨s,x⟩,⟨_,hx⟩,rfl⟩ y hy rfl; exact (hL n).1 hy ((hi _ _).mpr ((hK n).1 hx)))
    exact ⟨δ,p,fun s hs x hx => H _ ⟨(s,x),⟨hs,hx⟩,rfl⟩⟩
  choose δ pos gap using sep
  have large (n : ℕ) : ∃ r : ℝ, n ≤ r ∧ exp (-(r / (n+1))) < δ n := by
    have H := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by positivity : 0 < (n:ℝ)+1))
    exact ((eventually_ge_atTop (n:ℝ)).and (H.eventually (gt_mem_nhds (pos n)))).exists
  choose T big small using large
  have ht := tendsto_atTop_mono big tendsto_natCast_atTop_atTop
  have good := (hit_compact hp hi ha hK bK (fun n => d*T n)).and
    (hit_compact hp (A := Aᶜ) (by simp [hi]) ha.compl hL bL (fun n => d*T n))
  refine ⟨{x | (x ∈ A → ∀ᶠ n in atTop, Φ (d * T n) x ∈ K n) ∧
      (x ∈ Aᶜ → ∀ᶠ n in atTop, Φ (d * T n) x ∈ L n)},good,?_⟩
  intro x hx y hy rel hxa
  by_contra hya
  obtain ⟨s,c,hc,hclose⟩ := rel
  obtain ⟨n,ax,ay,cl,sn,cn⟩ := ((hx.1 hxa).and ((hy.2 hya).and ((ht.eventually hclose).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |s|)).and
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/c))))))).exists
  rw [← h.action] at cl
  have hn := (div_le_iff₀ hc).mp cn
  have le : T n / (n+1) ≤ c*T n := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ : 0 ≤ T n := (Nat.cast_nonneg _).trans (big n)
    nlinarith [mul_le_mul_of_nonneg_right hn h₁, mul_nonneg hc.le h₁]
  exact (gap n s (abs_le.mp sn) _ ax _ ay).not_gt
    (cl.trans_lt ((exp_le_exp.mpr (neg_le_neg le)).trans_lt (small n)))

end Gases.Hopf
