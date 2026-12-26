module

public import Gases.New.WindingJacobian

@[expose] public section
/-! A fundamental strip and its image under the correction. The image
is allowed to cross arbitrarily many period cells. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Change
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

abbrev Deck := AddSubgroup.zmultiples period

def wrap (x : Plane) : Particle := ((x.1:Angle),x.2)
def pick (y : Particle) : Plane := ((AddCircle.equivIco (2*π) 0 y.1).val,y.2)
def strip : Set Plane := Ioc 0 (0+2*π) ×ˢ univ

theorem wrap_pick (y : Particle) : wrap (pick y) = y :=
  Prod.ext ((AddCircle.equivIco (2*π) 0).symm_apply_apply y.1) rfl

theorem continuous_wrap : Continuous wrap :=
  ((show Continuous (fun x : ℝ => (x:Angle)) from QuotientAddGroup.continuous_mk).comp
    continuous_fst).prodMk continuous_snd

theorem quotient_wrap : Topology.IsQuotientMap wrap := by
  have o : IsOpenMap wrap :=
    (show IsOpenMap (fun x : ℝ => (x:Angle)) from QuotientAddGroup.isOpenMap_coe).prodMap
      IsOpenMap.id
  exact o.isQuotientMap continuous_wrap fun y => ⟨pick y,wrap_pick _⟩

theorem wrap_shift (x : Plane) (k : ℤ) : wrap (x+k • period) = wrap x := by
  apply Prod.ext
  · change ((x.1 + k • (2*π):ℝ):Angle) = x.1
    apply (QuotientAddGroup.eq (s:=AddSubgroup.zmultiples (2*π))).mpr
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-k,by rw [neg_smul]; abel⟩
  · change x.2 + k • (0:ℝ) = x.2
    rw [smul_zero,add_zero]

theorem same {x y : Plane} (h : wrap x = wrap y) : ∃ k : ℤ, y = x + k • period := by
  have a : (x.1:Angle) = y.1 := congrArg Prod.fst h
  have b : x.2 = y.2 := congrArg (fun z : Particle => z.2) h
  obtain ⟨k,e⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp a)
  refine ⟨k,Prod.ext ?_ ?_⟩
  · simp only [period,Prod.fst_add,Prod.smul_fst,e,add_neg_cancel_left]
  · simp [period,b]

theorem descend (f : Plane → ℝ) (s : ContDiff ℝ ∞ f) (p : ∀ x (k : ℤ), f (x+k • period) = f x)
    (pos : ∀ x, 0 < f x) :
    ∃ g : Particle → ℝ, Continuous g ∧ (∀ y, 0 < g y) ∧ g ∘ wrap = f := by
  let g := f ∘ pick
  have eq : g ∘ wrap = f := by
    funext x
    obtain ⟨k,hk⟩ := same (wrap_pick (wrap x)).symm
    change f (pick (wrap x)) = f x
    rw [hk,p]
  refine ⟨g,quotient_wrap.continuous_iff.mpr ?_,fun _ => pos _,eq⟩
  rw [eq]
  exact s.continuous

theorem strip_meas : MeasurableSet strip := measurableSet_Ioc.prod MeasurableSet.univ

theorem unique (x : Plane) : ∃! k : ℤ, x + k • period ∈ strip := by
  obtain ⟨k,hk,h⟩ := existsUnique_sub_zsmul_mem_Ioc anglePos.out x.1 0
  have e (m : ℤ) : x+m • period ∈ strip ↔ x.1 - (-m) • (2*π) ∈ Ioc 0 (0+2*π) := by
    simp [strip,period]
  refine ⟨-k,(e _).mpr (by simpa using! hk),fun m hm => ?_⟩
  rw [← h _ ((e m).mp hm),neg_neg]

theorem domain {A : Set Plane} (m : MeasurableSet A)
    (h : ∀ x, ∃! k : ℤ, x + k • period ∈ A) :
    IsAddFundamentalDomain Deck A volume := by
  apply IsAddFundamentalDomain.mk' m.nullMeasurableSet
  intro x
  obtain ⟨k,hk,h⟩ := h x
  refine ⟨⟨k • period,AddSubgroup.mem_zmultiples_iff.mpr ⟨_,rfl⟩⟩,?_,?_⟩
  · change k • period + x ∈ A
    rwa [add_comm]
  intro z hz
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp z.property
  change z.val + x ∈ A at hz
  rw [←hj,add_comm] at hz
  exact Subtype.ext (hj.symm.trans (congrArg (· • period) (h j hz)))

theorem fundamental : IsAddFundamentalDomain Deck strip volume := domain strip_meas unique

theorem image_domain {U : Plane → Plane} (l : LipschitzWith (1/2) U)
    (p : Function.Periodic U period) :
    IsAddFundamentalDomain Deck (move U '' strip) volume := by
  have h : move U '' strip = (homeo l).symm ⁻¹' strip := by
    ext y
    change y ∈ (homeo l) '' strip ↔ (homeo l).symm y ∈ strip
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [Homeomorph.symm_apply_apply]
    · exact fun h => ⟨_,h,(homeo l).apply_symm_apply y⟩
  rw [h]
  apply domain (strip_meas.preimage (homeo l).symm.continuous.measurable)
  intro x
  simp only [mem_preimage,inverse_add l p]
  exact unique _

theorem lifted_integral {f : Particle → ℝ≥0∞} (m : Measurable f) :
    ∫⁻ x in strip, f (wrap x) = ENNReal.ofReal (2*π) * ∫⁻ y, f y ∂angular.prod volume := by
  have mp : MeasurePreserving wrap (volume.restrict strip) (volume.prod volume) := by
    have H := (AddCircle.measurePreserving_mk (2*π) 0).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [strip,show (volume : Measure Plane) = volume.prod volume by rfl,
      ←Measure.prod_restrict,Measure.restrict_univ]
    exact H
  rw [mp.lintegral_comp m,AddCircle.volume_eq_smul_haarAddCircle,Measure.prod_smul_left,
    lintegral_smul_measure,smul_eq_mul]

end Gases.RingGas.Maxwell.Change
