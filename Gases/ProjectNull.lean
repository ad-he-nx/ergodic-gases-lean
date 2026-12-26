module

public import Gases.Ready

@[expose] public section
/-! Transporting null sets between the lift and any of the compact
covers. The exceptional set need not be Borel. -/
noncomputable section
namespace Gases.AC
open MeasureTheory Set Real Topology Filter Surface Pole ODE
open scoped ENNReal NNReal

variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ ε B k : ℝ}
  {p v w : State} {N : ℕ}

local instance acCirc : Fact (0 < 2*π) := ⟨by positivity⟩

lemma all_lifts [Fact (0 < side N)] {A : State → Prop} (h : ∀ᵐ p ∂spaceVol, A p) :
    ∀ᵐ x ∂geoVolume F k N, ∀ p : State, proj N p = x → A p := by
  let D := {p | ¬ A p}
  have zero : spaceVol D = 0 := ae_iff.mp h
  let bad := toMeasurable spaceVol D
  have shift : ∀ᵐ p ∂spaceVol, ∀ l : Surface.lattice N, (l:State)+p ∉ bad := by
    refine ae_all_iff.mpr fun l =>
      (measurePreserving_add_left spaceVol (l:State)).quasiMeasurePreserving.ae (p := fun x => x ∉ bad) ?_
    exact Hopf.null_iff_out.mp (show spaceVol bad = 0 from (measure_toMeasurable _).trans zero)
  let T := Surface.box N ∩ {p | ¬ ∀ l : Surface.lattice N, (l:State)+p ∉ bad}
  have hT : MeasurableSet T := by
    apply (box_meas N).inter
    rw [show {p | ¬ ∀ l : Surface.lattice N, (l:State)+p ∉ bad} =
      {p | ∀ l : Surface.lattice N, (l:State)+p ∉ bad}ᶜ from rfl]
    rw [setOf_forall]
    exact (MeasurableSet.iInter fun l => ((measurable_const.add measurable_id)
      (measurableSet_toMeasurable _ _)).compl).compl
  have inj : InjOn (proj N) (Surface.box N) := fun x hx y hy he =>
    (box_reps N (proj N y)).unique ⟨hx,he⟩ ⟨hy,rfl⟩
  have hm := hT.image_of_continuousOn_injOn (proj_cont N).continuousOn
    (inj.mono (show T ⊆ Surface.box N from inter_subset_left))
  have hz : flat N (proj N '' T) = 0 := by
    rw [flat,Measure.map_apply (proj_cont N).measurable hm,
      Measure.restrict_apply ((proj_cont N).measurable hm)]
    apply measure_mono_null _ (ae_iff.mp shift)
    rintro x ⟨⟨y,hy,he⟩,hx⟩
    exact (inj hy.1 hx he) ▸ hy.2
  have H : geoVolume F k N (proj N '' T) = 0 := withDensity_absolutelyContinuous _ _ hz
  filter_upwards [Hopf.null_iff_out.mp H] with x hx p hp
  obtain ⟨q,⟨hq,hqe⟩,_⟩ := box_reps N x
  by_contra hn
  refine hx ⟨q,⟨hq,fun a => ?_⟩,hqe⟩
  have e : p-q ∈ Surface.lattice N := (proj_sub N p q).trans (by rw [hp,hqe,sub_self])
  have u := a ⟨p-q,e⟩
  change p-q+q ∉ bad at u
  rw [sub_add_cancel] at u
  exact u (subset_toMeasurable spaceVol D hn)

lemma every_iterate [Fact (0 < side N)] (g : GeometricConclusions F Φ)
    (hk : 0 < k) (σ : ℝ) {A : State → Prop} (h : ∀ᵐ p ∂spaceVol, A p) :
    ∀ᵐ x ∂geoVolume F k N, ∀ n : ℕ, ∀ p : State,
      proj N p = descend N Φ (σ*n) x → A p :=
  ae_all_iff.mpr fun n => (g.preserves N k hk (σ*n)).quasiMeasurePreserving.ae (all_lifts h)

lemma translated (g : GeometricConclusions F Φ) {w : State} (hw : proj N w = 0)
    (s : ℝ) (x : State) : Φ s (x+w) = Φ s x + w :=
  g.flow.period (v := w) (fun y => g.periods.compatible (by rw [proj_add N,hw,add_zero])) s x

end Gases.AC
