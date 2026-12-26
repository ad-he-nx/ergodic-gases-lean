module

public import Gases.GeometricMeasure
public import Mathlib.MeasureTheory.Group.FundamentalDomain

@[expose] public section
/-! A compact-torus integration formula with any measurable set of unique
representatives. The unnormalized measure in position and angle is the
push-forward of ordinary Lebesgue measure on a half-open box. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory
open scoped ENNReal

abbrev spaceVol : Measure State :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)

def box (N : ℕ) : Set State :=
  (Ico 0 (side N) ×ˢ Ico 0 (side N)) ×ˢ Ico 0 (2*π)
def flat (N : ℕ) := (spaceVol.restrict (box N)).map (proj N)

lemma box_meas (N : ℕ) : MeasurableSet (box N) :=
  (measurableSet_Ico.prod measurableSet_Ico).prod measurableSet_Ico

lemma box_mass (N : ℕ) : spaceVol (box N) =
    ENNReal.ofReal (side N)*ENNReal.ofReal (side N)*ENNReal.ofReal (2*π) := by
  simp only [box,spaceVol,Measure.prod_prod,Real.volume_Ico,sub_zero]

instance flat_finite (N : ℕ) : IsFiniteMeasure (flat N) := by
  haveI : IsFiniteMeasure (spaceVol.restrict (box N)) :=
    isFiniteMeasure_restrict.mpr (by rw [box_mass]; finiteness)
  unfold flat
  infer_instance

lemma proj_add (N : ℕ) (p q : State) : proj N (p+q) = proj N p + proj N q := by simp [proj]
lemma proj_sub (N : ℕ) (p q : State) : proj N (p-q) = proj N p - proj N q := by simp [proj]
def lattice (N : ℕ) : AddSubgroup State where
  carrier := {x | proj N x = 0}
  add_mem' {p q} hp hq := (proj_add N p q).trans (by rw [show proj N p = 0 from hp,
    show proj N q = 0 from hq,add_zero])
  zero_mem' := by simp [proj]
  neg_mem' {p} hp := by
    change proj N (-p) = 0
    rw [← zero_sub,proj_sub,show proj N p = 0 from hp]
    simp [proj]

instance lattice_countable (N : ℕ) : Countable (lattice N) := by
  let f (z : ℤ × ℤ × ℤ) := ((z.1 • side N,z.2.1 • side N),z.2.2 • (2*π))
  have ok (z) : f z ∈ lattice N := by
    change proj _ _ = _
    simp [proj,f,AddCircle.coe_period]
  apply Function.Surjective.countable (f := fun z => (⟨f z,ok z⟩ : lattice N))
  rintro ⟨⟨⟨x,y⟩,a⟩,hp⟩
  change proj N ((x,y),a) = ((0,0),0) at hp
  simp only [proj,Prod.mk.injEq] at hp
  obtain ⟨i,hi⟩ := (AddCircle.coe_eq_zero_iff (side N)).mp hp.1.1
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff (side N)).mp hp.1.2
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (2*π)).mp hp.2
  exact ⟨(i,j,k),Subtype.ext (by simp only [f,hi,hj,hk])⟩

def Representatives (N : ℕ) (B : Set State) :=
  ∀ x : Bundle N, ∃! y, y ∈ B ∧ proj N y = x

variable {N : ℕ} {B : Set State}
lemma fundamental (hb : MeasurableSet B) (h : Representatives N B) :
    IsAddFundamentalDomain (lattice N) B spaceVol := by
  apply IsAddFundamentalDomain.mk' hb.nullMeasurableSet
  intro p
  obtain ⟨q,⟨hq,he⟩,hu⟩ := h (proj N p)
  have hz : q-p ∈ lattice N := (proj_sub N q p).trans (sub_eq_zero.mpr he)
  refine ⟨⟨q-p,hz⟩,?_,?_⟩
  · change q-p+p ∈ B
    rwa [sub_add_cancel]
  · intro l hl
    have e : proj N ((l:State)+p) = proj N p := by
      rw [proj_add,show proj N (l:State) = 0 from l.property,zero_add]
    exact Subtype.ext (eq_sub_iff_add_eq.mpr (hu _ ⟨hl,e⟩))

lemma Representatives.image {Φ : ℝ → State → State} {f : State → State}
    (h : Representatives N B) (d : Deck f) (g : CompleteFlow f Φ)
    (s : ℝ) : Representatives N (Φ s '' B) := by
  have a := action_descend d g N
  intro x
  obtain ⟨y,⟨hy,he⟩,hu⟩ := h (descend N Φ (-s) x)
  refine ⟨Φ s y,⟨⟨y,hy,rfl⟩,?_⟩,?_⟩
  · rw [← proj_flow d g,he,a.action,add_neg_cancel,a.start]
  · rintro _ ⟨⟨z,hz,rfl⟩,eq⟩
    have e := congrArg (descend N Φ (-s)) eq
    rw [proj_flow d g,g.action,neg_add_cancel,g.start] at e
    rw [hu z ⟨hz,e⟩]

lemma flow_image_meas {Φ : ℝ → State → State} {f : State → State}
    (g : CompleteFlow f Φ) (hb : MeasurableSet B) (s : ℝ) : MeasurableSet (Φ s '' B) := by
  have e : Φ s '' B = Φ (-s) ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,g.action,neg_add_cancel,g.start] using! hy
    · exact fun h => ⟨Φ (-s) x,h,by rw [g.action,add_neg_cancel,g.start]⟩
  have c : Continuous (Φ (-s)) := g.joint.comp (continuous_const.prodMk continuous_id)
  rw [e]
  exact c.measurable hb

local instance domainCircPos : Fact (0 < 2*π) := ⟨by positivity⟩

lemma ico_unique {p a b : ℝ} [Fact (0 < p)] (ha : a ∈ Ico 0 p) (hb : b ∈ Ico 0 p)
    (he : (a : AddCircle p) = (b : AddCircle p)) : a = b :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := p) (by simpa using! ha)
    (by simpa using! hb)).mp he

lemma box_reps (N : ℕ) [Fact (0 < side N)] : Representatives N (box N) := by
  rintro ⟨⟨x,y⟩,a⟩
  obtain ⟨i,hi,rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨j,hj,rfl⟩ := AddCircle.eq_coe_Ico y
  obtain ⟨k,hk,rfl⟩ := AddCircle.eq_coe_Ico a
  refine ⟨((i,j),k),⟨⟨⟨hi,hj⟩,hk⟩,rfl⟩,?_⟩
  rintro ⟨⟨u,v⟩,w⟩ ⟨⟨⟨hu,hv⟩,hw⟩,he⟩
  simp only [proj,Prod.mk.injEq] at he ⊢
  exact ⟨⟨ico_unique hu hi he.1.1,ico_unique hv hj he.1.2⟩,ico_unique hw hk he.2⟩

lemma domain_integral (N : ℕ) [Fact (0 < side N)] {Φ : ℝ → State → State} {f : State → State}
    (d : Deck f) (g : CompleteFlow f Φ) (s : ℝ) (H : Bundle N → ℝ) :
    (∫ x in Φ s '' box N, H (proj N x) ∂spaceVol) =
      ∫ x in box N, H (proj N x) ∂spaceVol := by
  have h := fundamental (flow_image_meas g (box_meas N) s) ((box_reps N).image d g s)
  haveI : VAddInvariantMeasure (lattice N) State spaceVol :=
    ⟨fun l B _ => measure_preimage_add spaceVol (l:State) B⟩
  apply h.setIntegral_eq (fundamental (box_meas N) (box_reps N))
  intro l x
  change H (proj N ((l:State)+x)) = _
  rw [proj_add,show proj N (l:State) = 0 from l.property,zero_add]

end Gases.Surface
