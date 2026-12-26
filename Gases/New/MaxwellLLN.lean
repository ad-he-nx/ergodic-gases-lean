module

public import Gases.Models

public import Gases.New.MaxwellGauss
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
/-! A common sequence space realizes all unprojected finite systems.
In particular the variables at finite N really are independent samples
from the product of angular Haar measure and a standard normal. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology
variable {n : ℕ}

abbrev Sequence := ℕ → Particle
def series : Measure Sequence := Measure.infinitePi (fun _ => equilibrium)
instance : IsProbabilityMeasure series := by unfold series; infer_instance

def draw (n : ℕ) (ω : Sequence) : Gas n :=
  (fun i => (ω i).1,fun i => (ω i).2)

def empirical (f : Particle → ℝ) (p : Gas n) := avg (fun i => f (label p i))

lemma label_cont (i : Fin n) : Continuous (fun p : Gas n => label p i) := by
  unfold label
  fun_prop

lemma empirical_cont {f : Particle → ℝ} (hf : Continuous f) :
    Continuous (empirical (n := n) f) :=
  avg_cont.comp (continuous_pi fun i => hf.comp (label_cont i))

lemma draw_eval (i : ℕ) : MeasurePreserving (fun ω : Sequence => ω i) series equilibrium :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => equilibrium) _

lemma independent : iIndepFun (fun (i : ℕ) (ω : Sequence) => ω i) series :=
  iIndepFun_infinitePi (P := fun _ => equilibrium) (X := fun _ => id)
    (fun _ => measurable_id)

theorem draw_law (n : ℕ) : MeasurePreserving (draw n) series (product n) := by
  have H : MeasurePreserving (fun (ω : Sequence) (i : Fin n) => ω i)
      series (Measure.pi fun _ : Fin n => equilibrium) := by
    refine ⟨Measurable.of_eval fun i => (draw_eval i).measurable,?_⟩
    have h := (iIndepFun_iff_map_fun_eq_pi_map
      (f := fun (i : Fin n) ω => ω i) (μ := series)
      (fun i => (draw_eval i).measurable.aemeasurable)).mp
      (independent.precomp Fin.val_injective)
    simpa only [(draw_eval _).map_eq] using! h
  exact (rearrange n).comp H

theorem empirical_lln {f : Particle → ℝ} (hm : Measurable f) (hi : Integrable f equilibrium) :
    ∀ᵐ ω ∂series, Tendsto (fun n => empirical f (draw n ω)) atTop
      (𝓝 (∫ p, f p ∂equilibrium)) := by
  let X (i : ℕ) (ω : Sequence) := f (ω i)
  have he (i : ℕ) : series.map (X i) = equilibrium.map f := by
    change series.map (f ∘ fun ω => ω i) = _
    rw [←Measure.map_map hm (draw_eval i).measurable,(draw_eval i).map_eq]
  have hx (i : ℕ) : Measurable (X i) := hm.comp (draw_eval i).measurable
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) series series :=
    ⟨(hx i).aemeasurable,(hx 0).aemeasurable,(he i).trans (he 0).symm⟩
  have hX : iIndepFun X series := independent.comp (fun _ => f) (fun _ => hm)
  have hi' : Integrable (X 0) series :=
    ((draw_eval 0).integrable_comp hi.aestronglyMeasurable).mpr hi
  have h := strong_law_ae_real X hi' (fun _ _ hij => hX.indepFun hij) hid
  have hint : (∫ ω, X 0 ω ∂series) = ∫ p, f p ∂equilibrium := by
    have hh := integral_map (μ := series) (draw_eval 0).measurable.aemeasurable
      (show AEStronglyMeasurable f _ from hm.aestronglyMeasurable)
    rw [(draw_eval 0).map_eq] at hh
    exact hh.symm
  rw [hint] at h
  filter_upwards [h] with ω hω
  apply hω.congr'
  exact Eventually.of_forall fun n => congrArg (· / (n:ℝ))
    (Fin.sum_univ_eq_sum_range (fun i => X i ω) n).symm

lemma velocity_integrable : Integrable (fun p : Particle => p.2) equilibrium := by
  have hi : Integrable id normal :=
    (memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
  exact ((measurePreserving_snd (μ := angular)).integrable_comp hi.aestronglyMeasurable).mpr hi

lemma velocity_sq_integrable : Integrable (fun p : Particle => p.2 ^ 2) equilibrium :=
  ((measurePreserving_snd (μ := angular)).integrable_comp
    normal_sq_integrable.aestronglyMeasurable).mpr normal_sq_integrable

lemma velocity_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ p, f p.2 ∂equilibrium) = ∫ x, f x ∂normal := by
  have h : MeasurePreserving Prod.snd equilibrium normal := measurePreserving_snd
  have hh := integral_map (μ := equilibrium) h.measurable.aemeasurable
    (show AEStronglyMeasurable f _ from hf.aestronglyMeasurable)
  rw [h.map_eq] at hh
  exact hh.symm

lemma lln_avg : ∀ᵐ ω ∂series,
    Tendsto (fun n => avg (draw n ω).2) atTop (𝓝 0) := by
  have h := empirical_lln measurable_snd velocity_integrable
  rw [velocity_integral (show Measurable (fun x : ℝ => x) from measurable_id),normal_mean] at h
  exact h

lemma lln_second : ∀ᵐ ω ∂series,
    Tendsto (fun n => second (draw n ω).2) atTop (𝓝 1) := by
  have h := empirical_lln (measurable_snd.pow_const (2:ℕ)) velocity_sq_integrable
  rw [velocity_integral (show Measurable (fun x : ℝ => x^2) by fun_prop),normal_second] at h
  exact h

end Gases.RingGas.Maxwell
