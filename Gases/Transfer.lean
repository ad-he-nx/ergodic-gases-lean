module

public import Gases.Models

public import Gases.Spectrum
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
/-! Transfer of ergodicity through changes of clock and measurable factors.
No mixing or common exceptional set of points for all times is needed. -/
noncomputable section
namespace Gases.Dynamics
open MeasureTheory Set Filter

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {ρ : Measure Y} {Φ Ψ : ℝ → X → X} {Θ : ℝ → Y → Y}

theorem ergodic_of_invariants (hp : Preserves μ Φ) (he : InvariantsConstant μ Φ) :
    SetErgodic μ Φ := by
  refine ⟨hp,?_⟩
  intro s hs hi
  let f := s.indicator (fun _ => (1:ℂ))
  have hm : Measurable f := measurable_const.indicator hs
  have hb : ∀ x, ‖f x‖ ≤ 1 := by
    intro x; by_cases h : x ∈ s <;> simp [f,h]
  have hf : ∀ t, ∀ᵐ x ∂μ, f (Φ t x) = f x := by
    intro t
    filter_upwards [hi t] with x hx
    by_cases h : x ∈ s <;> simp [f,h,hx]
  obtain ⟨z,hz⟩ := he f hm hb hf
  by_cases h : z = 0
  · right
    filter_upwards [hz] with x hx
    intro he'
    simp [f,h,he'] at hx
  · left
    filter_upwards [hz] with x hx
    by_contra hn
    simp [f,hn] at hx
    exact h hx.symm

theorem factor {q : X → Y} (hq : MeasurePreserving q μ ρ)
    (link : ∀ t, ∀ᵐ x ∂μ, q (Φ t x) = Θ t (q x))
    (he : InvariantsConstant μ Φ) : InvariantsConstant ρ Θ := by
  intro F hm hb hi
  have inv : ∀ t, ∀ᵐ x ∂μ, (F ∘ q) (Φ t x) = (F ∘ q) x := by
    intro t
    filter_upwards [link t,hq.quasiMeasurePreserving.ae (hi t)] with x hx hxe
    simp only [Function.comp_apply,hx,hxe]
  obtain ⟨z,hz⟩ := he (F ∘ q) (hm.comp hq.measurable) (fun x => hb _) inv
  refine ⟨z,?_⟩
  rw [← hq.map_eq]
  exact (ae_map_iff hq.measurable.aemeasurable (measurableSet_eq_fun hm measurable_const)).mpr hz

lemma clock_ae {p : ℝ → Prop} {τ : ℝ → ℝ} (hd : Differentiable ℝ τ) (hs : Function.Surjective τ)
    (h : ∀ᵐ t ∂volume, p (τ t)) : ∀ᵐ t ∂volume, p t := by
  rw [ae_iff] at h ⊢
  apply measure_mono_null _
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd.differentiableOn h)
  intro x hx
  obtain ⟨t,rfl⟩ := hs x
  exact ⟨t,hx,rfl⟩

lemma all_times (hp : Preserves μ Φ) (act : ∀ t s x, Φ t (Φ s x) = Φ (t+s) x)
    {F : X → ℂ} (h : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume, F (Φ t x) = F x) :
    ∀ s, ∀ᵐ x ∂μ, F (Φ s x) = F x := by
  intro s
  filter_upwards [h, (hp s).quasiMeasurePreserving.ae h] with x hx hy
  have hz := (measurePreserving_add_right volume s).quasiMeasurePreserving.ae hx
  obtain ⟨t,h₁,h₂⟩ := (hy.and hz).exists
  rw [act] at h₁
  exact h₁.symm.trans h₂

theorem time_change [IsFiniteMeasure ν] (hp : Preserves μ Φ)
    (act : ∀ t s x, Φ t (Φ s x) = Φ (t+s) x)
    (he : InvariantsConstant μ Φ) (hμ : μ ≪ ν) (hν : ν ≪ μ)
    (hm : Measurable (fun z : ℝ × X => Ψ z.1 z.2))
    (clock : ∀ x, ∃ τ : ℝ → ℝ, Differentiable ℝ τ ∧ Function.Surjective τ ∧
      ∀ t, Ψ t x = Φ (τ t) x) : InvariantsConstant ν Ψ := by
  intro F hf hb hi
  have h : ∀ᵐ x ∂ν, ∀ᵐ t ∂volume, F (Ψ t x) = F x :=
    (Measure.ae_ae_comm (p := fun t x => F (Ψ t x) = F x)
      (measurableSet_eq_fun (hf.comp hm) (hf.comp measurable_snd))).mp (Eventually.of_forall hi)
  have old : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume, F (Φ t x) = F x := by
    filter_upwards [h.filter_mono hμ.ae_le] with x hx
    obtain ⟨τ,hd,hs,eq⟩ := clock x
    apply clock_ae hd hs
    filter_upwards [hx] with t ht
    rw [← eq,ht]
  obtain ⟨z,hz⟩ := he F hf hb (all_times hp act old)
  exact ⟨z,hz.filter_mono hν.ae_le⟩

end Gases.Dynamics
