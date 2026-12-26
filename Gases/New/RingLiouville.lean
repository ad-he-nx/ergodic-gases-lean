module

public import Gases.New.RingError

@[expose] public section
/-! Passage from the volume-preserving shears to the exact Hamiltonian
flow on the zero momentum space, using convergence on open sets. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}

def cut (n i : ℕ) := {p : Gas n | ∑ j, (p.2 j)^2 < (i:ℝ)}

lemma cut_open (n i : ℕ) : IsOpen (cut n i) :=
  isOpen_lt (show Continuous (fun p : Gas n => ∑ j, p.2 j ^ 2) by fun_prop) continuous_const

lemma cut_finite (n i : ℕ) : ambient n (cut n i) ≠ ∞ := by
  rw [ambient,Measure.map_apply place_meas (cut_open n i).measurableSet]
  have sub : (place ⁻¹' cut n i) ⊆ univ ×ˢ ball (0:Hyper n) (√(i:ℝ)) := by
    intro z hz
    refine ⟨trivial,?_⟩
    rw [mem_ball_zero_iff,Real.lt_sqrt (norm_nonneg _),hyper_sq]
    exact hz
  have H := measure_mono (μ := bulk n) sub
  rw [Measure.prod_prod,measure_univ,one_mul] at H
  exact (H.trans_lt measure_ball_lt_top).ne

variable [NeZero n]

lemma physical_cont (hk : Small κ) (s : ℝ) : Continuous (physical (n := n) hk s) := by
  have h := (physical_action (n := n) hk).2.2.comp
    (show Continuous (fun p : Gas n => (s,p)) from continuous_const.prodMk continuous_id)
  simpa only [Function.comp_def] using! h

lemma open_bound (hk : Small κ) (t : ℝ) {U : Set (Gas n)} (hU : IsOpen U) :
    ambient n (physical hk t ⁻¹' U) ≤ ambient n U := by
  let L := fun N : ℕ => (leap κ (t*(N:ℝ)⁻¹) (n:=n))^[N]
  let V := fun i : ℕ => {p : Space n | ∀ N ≥ i, place (L N p) ∈ U}
  have sub : place ⁻¹' (physical hk t ⁻¹' U) ⊆ ⋃ i, V i := by
    intro p hp
    obtain ⟨i,hi⟩ := eventually_atTop.1 ((place_limit hk t p).eventually (hU.mem_nhds hp))
    exact mem_iUnion.mpr ⟨i,hi⟩
  have grow : Monotone V := fun _ _ h _ hp N hN => hp N (h.trans hN)
  rw [ambient,Measure.map_apply place_meas ((physical_cont hk t).measurable hU.measurableSet),
    Measure.map_apply place_meas hU.measurableSet]
  apply (measure_mono sub).trans
  rw [grow.measure_iUnion]
  refine iSup_le fun i => ?_
  have mp : MeasurePreserving (L i) (bulk n) (bulk n) := (leap_preserves κ _).iterate _
  rw [←mp.measure_preimage (place_meas hU.measurableSet).nullMeasurableSet]
  exact measure_mono (show V i ⊆ L i ⁻¹' (place ⁻¹' U) from fun _ hp => hp i le_rfl)

theorem ambient_preserves (hk : Small κ) (t : ℝ) :
    MeasurePreserving (physical hk t) (ambient n) (ambient n) := by
  have C := physical_cont (n:=n) hk t
  refine ⟨C.measurable,Eq.symm ?_⟩
  apply Measure.ext_of_generateFrom_of_iUnion {s : Set (Gas n) | IsOpen s} (cut n)
    BorelSpace.measurable_eq isPiSystem_isOpen _ (cut_open n) (cut_finite n)
  · intro U hU
    change IsOpen U at hU
    rw [Measure.map_apply C.measurable hU.measurableSet]
    refine le_antisymm ?_ (open_bound hk t hU)
    have h := open_bound hk (-t) (hU.preimage C)
    rw [preimage_preimage,show (fun p => physical hk t (physical hk (-t) p)) = (id : Gas n → Gas n)
      from funext fun p => by simp only [(physical_action hk).2.1,
        add_neg_cancel,(physical_action hk).1,id_eq],preimage_id] at h
    exact h
  · exact eq_univ_of_forall fun p => mem_iUnion.mpr (exists_nat_gt (∑ j, p.2 j ^ 2))
end Gases.RingGas
