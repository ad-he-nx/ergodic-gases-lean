module

public import Gases.Models

public import Gases.New.MaxwellConsequences

@[expose] public section
/-! Exchangeability of the shell and each angle-conditioned law, proved
through their Gaussian representations. Permutations also preserve
the empirical Wasserstein balls and commute with time evolution. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

open Scattering
variable {κ ε : ℝ} {n : ℕ} (σ : Equiv.Perm (Fin n))

lemma exchange_pi {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Fin n → E => x ∘ σ)
      (Measure.pi (fun _ => μ)) (Measure.pi (fun _ => μ)) := by
  have he : (fun x : Fin n → E => x ∘ σ) =
      (MeasurableEquiv.piCongrLeft (fun _ => E) σ.symm : (Fin n → E) → Fin n → E) := by
    funext x j
    obtain ⟨i,rfl⟩ := σ.symm.surjective j
    rw [MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => E) x i]
    exact congrArg x (σ.apply_symm_apply _)
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ => μ) σ.symm

lemma available_perm (κ : ℝ) (x : Positions n) :
    available κ (lift (x ∘ σ)) = available κ (lift x) := by
  have hu (k θ : ℝ) : mode (lift (x ∘ σ)) k θ = mode (lift x) k θ :=
    congrArg ((n:ℝ)⁻¹ * ·) (Equiv.sum_comp σ (fun i => cos (k*lift x i+θ)))
  simp only [available,contrast,power,hu]

lemma exchange_positions (κ : ℝ) :
    MeasurePreserving (fun x : Positions n => x ∘ σ) (positionsLaw κ n) (positionsLaw κ n) := by
  suffices hh : MeasurePreserving (fun x : Positions n => x ∘ σ) (massPos κ n) (massPos κ n) from
    hh.smul_measure _
  have hx : MeasurePreserving (fun x : Positions n => x ∘ σ) (uniform n) (uniform n) :=
    exchange_pi σ angular
  refine ⟨hx.measurable,Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  rw [lintegral_map hf hx.measurable,massPos,
    lintegral_withDensity_eq_lintegral_mul _ (weight_meas κ)
      (show Measurable (fun x : Positions n => f (x ∘ σ)) from hf.comp hx.measurable),
    lintegral_withDensity_eq_lintegral_mul _ (weight_meas κ) hf]
  have h := lintegral_map ((weight_meas κ).mul hf) hx.measurable (μ := uniform n)
  rw [hx.map_eq] at h
  simp only [Pi.mul_apply,weight,available_perm σ] at h ⊢
  exact h.symm

lemma relabel_meas : Measurable (relabel σ) := by
  exact (exchange_pi σ angular).measurable.prodMap (exchange_pi σ normal).measurable

lemma corrected_perm (κ : ℝ) :
    relabel σ ∘ (corrected κ) = (corrected κ) ∘ relabel σ := by
  funext p
  have hu (v : Vec n) : avg (v ∘ σ) = avg v :=
    congrArg (· / (n:ℝ)) (Equiv.sum_comp σ v)
  have he (v : Vec n) : second (v ∘ σ) = second v := hu (fun i => v i ^ 2)
  simp only [Function.comp_apply,corrected,relabel,ratio,spread,hu,he,available_perm σ]
  rfl

variable [NeZero n]

lemma exchange_shell (hk : Small κ) : Exchangeable (shellLaw κ n) := by
  intro σ
  haveI := positions_probability hk n
  have hx := exchange_positions σ κ
  have hv : MeasurePreserving (fun v : Vec n => v ∘ σ) (normals n) (normals n) :=
    exchange_pi σ normal
  have hm := relabel_meas σ
  refine ⟨hm,?_⟩
  rw [← (corrected_law κ).map_eq,Measure.map_map hm (corrected_meas κ),corrected_perm,
    ← Measure.map_map (corrected_meas κ) hm]
  have he : (tilted κ n).map (relabel σ) = tilted κ n := by
    change ((positionsLaw κ n).prod (normals n)).map
      (Prod.map (fun x : Positions n => x ∘ σ) (fun v : Vec n => v ∘ σ)) = _
    rw [←Measure.map_prod_map _ _ hx.measurable hv.measurable,hx.map_eq,hv.map_eq]
    rfl
  rw [he]

lemma exchange_choice (hk : Small κ) {ρ : Measure (Gas n)} (hρ : choiceLaw κ ρ) :
    Exchangeable ρ := by
  rcases hρ with rfl|⟨γ,rfl⟩
  · exact exchange_shell hk
  intro σ
  have hm := (exchange_shell (n := n) hk) σ
  have he : relabel σ ∘ (tune γ) = (tune γ) ∘ relabel σ := by
    funext p
    have hu : J (relabel σ p) = J p := Equiv.sum_comp σ p.1
    rw [Function.comp_apply,Function.comp_apply,tune,tune,hu]
    rfl
  refine ⟨hm.measurable,?_⟩
  rw [conditioned,Measure.map_map hm.measurable (tune_meas _),he,
    ←Measure.map_map (tune_meas _) hm.measurable,hm.map_eq]

lemma level_perm (κ : ℝ) (p : Gas n) :
    relabel σ p ∈ level κ n ↔ p ∈ level κ n := by
  change (lift (p.1 ∘ σ),p.2 ∘ σ) ∈ shell κ n ↔ (lift p.1,p.2) ∈ shell κ n
  rw [shell_iff,shell_iff,available_perm]
  simp only [Function.comp_apply,Equiv.sum_comp σ p.2,Equiv.sum_comp σ (fun i => p.2 i ^ 2)]

lemma wasserstein_perm {μ : Measure Particle} [IsProbabilityMeasure μ] (hi : FirstMoment μ)
    (p : Gas n) : wasserstein μ (relabel σ p) = wasserstein μ p := by
  have ht (F : Probe) : test (relabel σ p) F = test p F :=
    congrArg ((n:ℝ)⁻¹ * ·) (Equiv.sum_comp σ (fun i => F.eval (p.1 i,p.2 i)))
  exact le_antisymm ((control_law_iff hi).mp fun F => by
    rw [ht];exact general_wasserstein hi p F) ((control_law_iff hi).mp fun F => by
      rw [←ht];exact general_wasserstein hi _ F)

lemma ball_perm (h : Scattering.Data κ ε) (p : Gas n) :
    relabel σ p ∈ ballSet h.initial κ n ↔ p ∈ ballSet h.initial κ n := by
  simp only [ballSet,mem_setOf,level_perm,wasserstein_perm σ h.moment]

end Gases.RingGas.Maxwell
