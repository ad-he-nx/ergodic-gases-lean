module

public import Gases.New.MaxwellExchange
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
/-! For an exchangeable ensemble the without-replacement average is
exactly the expectation tested on any particular set of distinct labels,
including after an equivariant deterministic flow. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

open Scattering
variable {κ ε δ B L : ℝ} {n k : ℕ} {ρ : Measure (Gas n)}
variable {F : (Fin k → Particle) → ℝ} {X : Gas n → Gas n}

lemma perm_embeddings (i j : Fin k ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ b, σ (i b) = j b := by
  classical
  let e := i.toEquivRange.symm.trans j.toEquivRange
  refine ⟨e.extendSubtype,fun b => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ (show i b ∈ range i from ⟨b,rfl⟩)]
  change (e (i.toEquivRange b)).val = _
  rw [show e (i.toEquivRange b) = j.toEquivRange b by simp [e]]
  rfl

lemma Reads.observable_cont (hF : Reads F B L) (i : Fin k → Fin n) :
    Continuous (fun p : Gas n => observe F p i) :=
  hF.cont.comp (show Continuous (fun p : Gas n => fun b => (p.1 (i b),p.2 (i b))) by fun_prop)

lemma Reads.observe_int [IsFiniteMeasure ρ] (hF : Reads F B L)
    (hx : Measurable X) (i : Fin k → Fin n) :
    Integrable (fun p => observe F (X p) i) ρ :=
  (integrable_const B).mono' (((hF.observable_cont i).measurable.comp hx).aestronglyMeasurable)
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hF.1 _)

lemma Reads.sample_int [IsFiniteMeasure ρ] (hF : Reads F B L)
    (hx : Measurable X) :
    Integrable (fun p => sampleDistinct (observe F (X p))) ρ :=
  (integrable_finsetSum _ (fun i : Fin k ↪ Fin n => fun _ =>
    hF.observe_int hx i)).const_mul _

lemma Reads.sample_bound (hF : Reads F B L) (p : Gas n) :
    |sampleDistinct (observe F p)| ≤ B := by
  have hb : 0 ≤ B := (abs_nonneg _).trans (hF.1 0)
  rw [sampleDistinct,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (Fintype.card (Fin k ↪ Fin n):ℝ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun (j : Fin k ↪ Fin n) _ =>
      show |observe F p j| ≤ B from hF.1 _))) (by positivity)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc]
  exact mul_le_of_le_one_left hb inv_mul_le_one

lemma Reads.target_bound (hF : Reads F B L) : |∫ y, F y ∂iid k| ≤ B := by
  haveI : IsProbabilityMeasure (iid k) := by unfold iid; infer_instance
  have hu := norm_integral_le_of_norm_le_const (μ := iid k) (f := F) (C := B)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hF.1 x)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using! hu

lemma Exchangeable.average [IsProbabilityMeasure ρ] (hρ : Exchangeable ρ)
    (hF : Reads F B L) (hx : Measurable X)
    (he : ∀ σ p, X (relabel σ p) = relabel σ (X p))
    (i : Fin k ↪ Fin n) :
    (∫ p, observe F (X p) i ∂ρ) = ∫ p, sampleDistinct (observe F (X p)) ∂ρ := by
  letI : Nonempty (Fin k ↪ Fin n) := ⟨i⟩
  have heq (j : Fin k ↪ Fin n) :
      (∫ p, observe F (X p) j ∂ρ) = ∫ p, observe F (X p) i ∂ρ := by
    obtain ⟨σ,hσ⟩ := perm_embeddings i j
    have hu := integral_map (f := fun p => observe F (X p) i)
      (hρ σ).aemeasurable (((hF.observable_cont i).measurable.comp hx).aestronglyMeasurable)
    rw [(hρ σ).map_eq] at hu
    simp only [he] at hu
    simpa only [observe,relabel,Function.comp_apply,hσ] using! hu.symm
  rw [show (fun p => sampleDistinct (observe F (X p))) =
    (fun p => (Fintype.card (Fin k ↪ Fin n):ℝ)⁻¹ *
      ∑ j : Fin k ↪ Fin n, observe F (X p) j) from rfl,integral_const_mul,
    integral_finsetSum _ (fun j : Fin k ↪ Fin n => fun _ => hF.observe_int hx j)]
  simp_rw [heq]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

lemma Exchangeable.prediction [IsProbabilityMeasure ρ] (hρ : Exchangeable ρ)
    (hF : Reads F B L) (hx : Measurable X)
    (he : ∀ σ p, X (relabel σ p) = relabel σ (X p))
    (hp : ∀ᵐ p ∂ρ, Prediction k B L δ (X p))
    (i : Fin k ↪ Fin n) :
    |(∫ p, observe F (X p) i ∂ρ) - ∫ y, F y ∂iid k| ≤ δ := by
  have hu := norm_integral_le_of_norm_le_const (μ := ρ)
    (f := fun p => sampleDistinct (observe F (X p)) - ∫ y, F y ∂iid k) (C := δ)
    (hp.mono fun p h => by rw [Real.norm_eq_abs]; exact (h.2 _ hF).le)
  rw [hρ.average hF hx he i]
  simpa only [integral_sub (hF.sample_int hx) (integrable_const _),
    integral_const,probReal_univ,one_smul,Real.norm_eq_abs,mul_one] using hu

end Gases.RingGas.Maxwell
