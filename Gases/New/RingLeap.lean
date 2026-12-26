module

public import Gases.New.RingAmbient

@[expose] public section
/-! Symplectic Euler on the zero-momentum hyperplane as two shears. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
abbrev Space (n : ℕ) := Positions n × Hyper n
abbrev bulk (n : ℕ) := (uniform n).prod (volume : Measure (Hyper n))

lemma shear_volume {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddGroup Y] [MeasurableAdd₂ Y] (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] [ν.IsAddLeftInvariant]
    {f : X → Y} (h : Measurable f) :
    MeasurePreserving (fun z : X × Y => (z.1,f z.1 + z.2)) (μ.prod ν) (μ.prod ν) := by
  have m : Measurable (fun z : X × Y => (z.1,f z.1 + z.2)) :=
    measurable_fst.prodMk ((h.comp measurable_fst).add measurable_snd)
  refine ⟨m,?_⟩
  ext A hA
  rw [Measure.map_apply m hA,Measure.prod_apply (m hA),Measure.prod_apply hA]
  apply lintegral_congr
  intro x
  exact (measurePreserving_add_left ν (f x)).measure_preimage
    (measurable_prodMk_left hA).nullMeasurableSet

def impulse (κ : ℝ) (x : Positions n) : Hyper n :=
  ⟨WithLp.toLp 2 (acc κ (lift x)),sum_acc κ (lift x)⟩

lemma impulse_meas (κ : ℝ) : Measurable (impulse (n := n) κ) := by
  have m : Continuous (fun x : Vec n => (WithLp.toLp 2 (acc κ x) : EuclideanSpace ℝ (Fin n))) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (show Continuous (acc (n := n) κ) from ?_)
    unfold acc K
    fun_prop
  exact (m.measurable.comp lift_meas).subtype_mk

def freeShift (h : ℝ) (v : Hyper n) := wrap (h • (fun i => v.val i : Vec n))

def leap (κ h : ℝ) (p : Space n) : Space n :=
  let v := h • impulse κ p.1 + p.2
  (freeShift h v + p.1,v)

lemma leap_preserves (κ h : ℝ) : MeasurePreserving (leap κ h) (bulk n) (bulk n) := by
  have hk := shear_volume (uniform n) (volume : Measure (Hyper n))
    ((impulse_meas κ).const_smul h)
  have f : Measurable (freeShift (n := n) h) :=
    (wrap_cont.comp ((show Continuous (fun _ : Hyper n => h) from continuous_const).smul (continuous_pi fun i => hyper_coord i))).measurable
  have hd := shear_volume volume (uniform n) f
  exact Measure.measurePreserving_swap.comp (hd.comp (Measure.measurePreserving_swap.comp hk))

def step (κ h : ℝ) (p : State n) : State n :=
  let v := h • acc κ p.1 + p.2
  (h • v + p.1,v)

lemma leap_projects (κ h : ℝ) {z : Space n} {p : State n} (e : place z = cover p) :
    place (leap κ h z) = cover (step κ h p) := by
  have hx : z.1 = wrap p.1 := congrArg Prod.fst e
  have hv : (fun i => z.2.val i) = p.2 := congrArg Prod.snd e
  have he : acc κ (lift z.1) = acc κ p.1 := congrArg Prod.snd
    (field_compatible (κ := κ) (p := (lift z.1,p.2)) (q := p)
      (by simp [cover,hx]))
  have hvel : (fun i => (h • impulse κ z.1 + z.2).val i) = h • acc κ p.1 + p.2 := by
    change h • acc κ (lift z.1) + (fun i => z.2.val i) = _
    rw [he,hv]
  refine Prod.ext ?_ hvel
  change wrap (h • (fun i => (h • impulse κ z.1 + z.2).val i)) + z.1 = _
  rw [hvel,hx]
  rfl

lemma leap_iter (κ h : ℝ) (k : ℕ) {z : Space n} {p : State n} (e : place z = cover p) :
    place ((leap κ h)^[k] z) = cover ((step κ h)^[k] p) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact leap_projects κ h ih
end Gases.RingGas
