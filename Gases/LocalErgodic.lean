module

public import Gases.Hopf

@[expose] public section
/-! Local-to-global part of Burns–Gerber. The analytic input in the
local argument concerns weak stable and unstable intersections. -/
noncomputable section
namespace Gases.Hopf
open MeasureTheory Set Real Topology Filter Dynamics Surface
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} {Φ : ℝ → X → X} {A U : Set X}

/-- A local intersection property for weak stable and unstable orbits.
Here the exceptional sets depend on the prescribed null set. -/
def Bridges (μ : Measure X) (Φ : ℝ → X → X) (V : Set X) : Prop :=
  ∀ G : Set X, (∀ᵐ x ∂μ, x ∈ G) →
    ∃ x ∈ G, ∀ᵐ y ∂μ, y ∈ V → ∃ z ∈ G, leaf Φ 1 x z ∧ leaf Φ (-1) y z

def Accessible (μ : Measure X) (Φ : ℝ → X → X) (U : Set X) :=
  ∀ p ∈ U, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ Bridges μ Φ V

/-- A Borel transversal family. The two null-set conditions separate
absolute continuity along stable sheets from the absolute continuity
of the projection along unstable curves onto a fixed stable sheet. -/
structure Sheets (μ : Measure X) (Φ : ℝ → X → X) (V : Set X)
    (σ : X → Measure X) : Prop where
  stable : ∀ᵐ x ∂μ, x ∈ V → ∀ᵐ z ∂σ x, leaf Φ 1 x z
  disintegration : ∀ G : Set X, (∀ᵐ x ∂μ, x ∈ G) → ∀ᵐ x ∂μ, x ∈ V → ∀ᵐ z ∂σ x, z ∈ G
  crossing : ∀ᵐ x ∂μ, x ∈ V → ∀ S : Set X, (∀ᵐ z ∂σ x, z ∈ S) →
    ∀ᵐ y ∂μ, y ∈ V → ∃ z ∈ S, leaf Φ (-1) y z

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma null_iff_out {V : Set X} : μ V = 0 ↔ ∀ᵐ x ∂μ, x ∉ V := by
  simp [ae_iff]

omit [BorelSpace X] [SecondCountableTopology X] in
lemma Sheets.bridges {V : Set X} {σ : X → Measure X} (s : Sheets μ Φ V σ) (v : μ V ≠ 0) :
    Bridges μ Φ V := by
  intro G hG
  have H := hG.and (s.stable.and ((s.disintegration G hG).and s.crossing))
  have E : ∃ x ∈ V, x ∈ G ∧ (∀ᵐ z ∂σ x, leaf Φ 1 x z) ∧ (∀ᵐ z ∂σ x, z ∈ G) ∧
      ∀ S : Set X, (∀ᵐ z ∂σ x, z ∈ S) → ∀ᵐ y ∂μ, y ∈ V → ∃ z ∈ S, leaf Φ (-1) y z := by
    by_contra ht
    apply v
    rw [null_iff_out]
    filter_upwards [H] with x hx hxv
    exact ht ⟨x,hxv,hx.1,hx.2.1 hxv,hx.2.2.1 hxv,hx.2.2.2 hxv⟩
  obtain ⟨x,_,hx,hs,hg,hu⟩ := E
  refine ⟨x,hx,?_⟩
  filter_upwards [hu {z | z ∈ G ∧ leaf Φ 1 x z} (hg.and hs)] with y hy hv
  obtain ⟨z,⟨gz,sz⟩,uz⟩ := hy hv
  exact ⟨z,gz,sz,uz⟩

/- The union of any family of open sets on which a predicate holds
almost everywhere has the same property. -/
omit [BorelSpace X] in
lemma ae_open_union {ι : Type*} (V : ι → Set X) (o : ∀ i, IsOpen (V i))
    {P : X → Prop} (h : ∀ i, ∀ᵐ x ∂μ, x ∈ V i → P x) :
    ∀ᵐ x ∂μ, x ∈ ⋃ i, V i → P x := by
  obtain ⟨T,ht,e⟩ := TopologicalSpace.isOpen_iUnion_countable V o
  haveI := ht.to_subtype
  have H : ∀ᵐ x ∂μ, ∀ i : T, x ∈ V i → P x := ae_all_iff.mpr (fun i => h i)
  rw [← e]
  filter_upwards [H] with x hx hV
  obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp hV
  exact hx ⟨i,hi⟩ xi

def region (μ : Measure X) (A : Set X) :=
  ⋃ i : {V : Set X // IsOpen V ∧ ∀ᵐ x ∂μ, x ∈ V → x ∈ A}, i.val

omit [BorelSpace X] [SecondCountableTopology X] in
lemma region_open (μ : Measure X) (A : Set X) : IsOpen (region μ A) :=
  isOpen_iUnion (fun i => i.property.1)

omit [BorelSpace X] in
lemma region_ae (μ : Measure X) (A : Set X) :
    ∀ᵐ x ∂μ, x ∈ region μ A → x ∈ A :=
  ae_open_union _ (fun i => i.property.1) (fun i => i.property.2)

variable [CompactSpace X] [IsFiniteMeasure μ]

lemma leaf_full (h : TorusAction Φ) (hp : Preserves μ Φ) (ha : MeasurableSet A)
    (hi : ∀ s x, Φ s x ∈ A ↔ x ∈ A) (d : ℝ) :
    ∃ G : Set X, (∀ᵐ x ∂μ, x ∈ G) ∧ ∀ x ∈ G, ∀ y ∈ G, leaf Φ d x y → (x ∈ A ↔ y ∈ A) := by
  obtain ⟨G,hG,u⟩ := ordered_hopf h hp ha hi d
  obtain ⟨H,hH,v⟩ := ordered_hopf h hp ha.compl (by simp [hi]) d
  exact ⟨G ∩ H,hG.and hH,fun x hx y hy rel => ⟨u x hx.1 y hy.1 rel,
    fun a => by_contra fun b => v x hx.2 y hy.2 rel b a⟩⟩

lemma local_side (h : TorusAction Φ) (hp : Preserves μ Φ) (ha : MeasurableSet A)
    (hi : ∀ s x, Φ s x ∈ A ↔ x ∈ A) (b : Accessible μ Φ U) :
    U ⊆ region μ A ∪ region μ Aᶜ := by
  obtain ⟨G,hG,u⟩ := leaf_full h hp ha hi 1
  obtain ⟨H,hH,v⟩ := leaf_full h hp ha hi (-1)
  intro p hpu
  obtain ⟨V,o,hpV,hb⟩ := b p hpu
  obtain ⟨x,hx,cross⟩ := hb (G ∩ H) (hG.and hH)
  have he : ∀ᵐ y ∂μ, y ∈ V → (y ∈ A ↔ x ∈ A) := by
    filter_upwards [hH,cross] with y hy hcy vy
    obtain ⟨z,hz,h₁,h₂⟩ := hcy vy
    exact (v y hy z hz.2 h₂).trans (u x hx.1 z hz.1 h₁).symm
  by_cases hxA : x ∈ A
  · left
    exact mem_iUnion.mpr ⟨⟨V,o,he.mono fun _ hy hv => (hy hv).mpr hxA⟩,hpV⟩
  · right
    exact mem_iUnion.mpr ⟨⟨V,o,he.mono fun _ hy hv a => hxA ((hy hv).mp a)⟩,hpV⟩

omit [CompactSpace X] [IsFiniteMeasure μ] [BorelSpace X] in
lemma propagate (h : TorusAction Φ) (hp : Preserves μ Φ) (o : IsOpen U)
    (sat : ∀ᵐ x ∂μ, ∃ s, Φ s x ∈ U) (hi : ∀ s x, Φ s x ∈ A ↔ x ∈ A)
    (sub : U ⊆ region μ A) : ∀ᵐ x ∂μ, x ∈ A := by
  have H (s : ℝ) : ∀ᵐ x ∂μ, x ∈ Φ s ⁻¹' U → x ∈ A := by
    filter_upwards [(hp s).quasiMeasurePreserving.ae (region_ae μ A)] with x hx hv
    exact (hi s x).mp (hx (sub hv))
  filter_upwards [sat,ae_open_union _ (fun s => o.preimage (Dynamics.TorusAction.atTime h s)) H]
    with x hx hc
  exact hc (mem_iUnion.mpr hx)

theorem hopf_ergodic [μ.IsOpenPosMeasure] (h : TorusAction Φ) (hp : Preserves μ Φ)
    (o : IsOpen U) (c : IsPreconnected U) (sat : ∀ᵐ x ∂μ, ∃ s, Φ s x ∈ U)
    (b : Accessible μ Φ U) : SetErgodic μ Φ := by
  refine ⟨hp,?_⟩
  intro A ha hi
  let B := core Φ A
  have hb : ∀ s x, Φ s x ∈ B ↔ x ∈ B := core_invariant h A
  have cover := local_side h hp (core_meas h ha) hb b
  have dis : U ∩ (region μ B ∩ region μ Bᶜ) = ∅ := by
    have H : μ (region μ B ∩ region μ Bᶜ) = 0 := by
      rw [null_iff_out]
      filter_upwards [region_ae μ B,region_ae μ Bᶜ] with x hx hy a
      exact hy a.2 (hx a.1)
    have e : region μ B ∩ region μ Bᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (fun ne => ((region_open _ _).inter (region_open _ _)).measure_pos μ ne |>.ne' <| H)
    rw [e,inter_empty]
  rcases (isPreconnected_iff_subset_of_disjoint.mp c _ _ (region_open _ _)
      (region_open _ _) cover dis) with yes|no
  · left
    filter_upwards [propagate h hp o sat hb yes,core_ae h ha hi] with x hx q using q.mp hx
  · right
    filter_upwards [propagate h hp o sat (A := Bᶜ) (by simp [hb]) no,core_ae h ha hi]
      with x hx q using fun h' => hx (q.mpr h')
end Gases.Hopf
