module

public import Gases.Models

public import Gases.New.CenterTransport

@[expose] public section
/-! Henriksson's Corollary 3 on prescribed momenta. It applies to the actual
motions through the physical states, with the original normalized shell
measure for each scaled potential. -/
noncomputable section
namespace Gases.CenterTheory
open Set Real MeasureTheory Filter Dynamics Micro Topology
open Surface hiding U
open General (U)
open Mechanics (norm2 Plane)
open scoped ENNReal

variable {F : ℝ → ℝ → ℝ} {c : ℝ} {P : Momentum}

lemma Good.necessary (h : Good F P) : Irrational P := by
  obtain ⟨_,m,e⟩ := h
  exact m.necessary e

theorem Good.scale (h : Good F (input P c)) (hc : 0 < c) : Good (scaled F c) P := by
  obtain ⟨S,m,e⟩ := h
  exact ⟨scaleMotion hc S,scale_motion m hc,(scale_ergodicity m hc).mpr e⟩

lemma dot_input (n : Mode) (P : Momentum) (c : ℝ) : dot n (input P c) = dot n P / c := by
  simp only [dot,input,add_div,mul_div_assoc]

/-- At fixed irrational P, the ray c ↦ P/c meets each proper rational-normal
affine line in at most one point. -/
lemma input_mem_line (h : Irrational P) (hc : 0 < c) {L : Line}
    (e : input P c ∈ L.carrier) : c = dot L.normal P / L.offset := by
  change dot L.normal (input P c) = L.offset at e
  rw [dot_input] at e
  have hn := h L.normal L.nonzero
  rw [←e]
  field_simp

theorem exceptional_countable (h : General.Realized F) (hp : Irrational P) :
    {c : ℝ | 0 < c ∧ ¬Good (scaled F c) P}.Countable := by
  obtain ⟨I,A,H⟩ := h
  obtain ⟨L,hL,E⟩ := H.square_ergodic
  apply (hL.image (fun l => dot l.normal P / l.offset)).mono
  intro c hc
  by_contra hn
  have K : input P c ∉ ⋃ l ∈ L, l.carrier := by
    intro he
    obtain ⟨l,hl,e⟩ := mem_iUnion₂.mp he
    exact hn ⟨l,hl,(input_mem_line hp hc.1 e).symm⟩
  exact hc.2 (Good.scale ⟨_,motion_of_physical H _,E _ K⟩ hc.1)

/-- Irrationality is necessary and sufficient for some positive strength
to give an ergodic motion. It then suffices for all but countably many. -/
theorem strength_iff (h : General.Realized F) (P : Momentum) :
    (∃ c > (0:ℝ), Good (scaled F c) P) ↔ Irrational P := by
  refine ⟨?_,fun hp => ?_⟩
  · rintro ⟨c,_,e⟩
    exact e.necessary
  · by_contra! H
    have J : (Ioi (0:ℝ)).Countable := by
      apply (exceptional_countable h hp).mono
      intro c hc
      exact ⟨hc,H c hc⟩
    have m := J.measure_zero (volume : Measure ℝ)
    simp at m

theorem prescribed (h : General.Realized F) (P : Momentum) :
    ((∃ c > (0:ℝ), Good (scaled F c) P) ↔ Irrational P) ∧
    (Irrational P → {c : ℝ | 0 < c ∧ ¬Good (scaled F c) P}.Countable) ∧
    ∀ c : ℝ, 0 < c →
      U (scaled F c) = (fun x y => c^2 * U F x y) ∧
      (Approx.Analytic₂ (U F) → Approx.Analytic₂ (U (scaled F c))) ∧
      (∃ S, Motion (scaled F c) P S) := by
  refine ⟨strength_iff h P,exceptional_countable h,?_⟩
  obtain ⟨I,A,H⟩ := h
  intro c hc
  exact ⟨scaled_U F hc,fun a => scaled_analytic a hc,
    _,scale_motion (motion_of_physical H (input P c)) hc⟩

/- Independent of the geometric parameterization of the potentials.
In particular, no preassigned nonresonant momentum is excluded. -/

theorem prescribed_of_realized (h : General.Realized F) : PrescribedStrength F := ⟨h,prescribed h⟩

end Gases.CenterTheory

namespace Gases
open Real Set Filter Topology Surface CenterTheory
open Approx (Analytic₂ geoLog)
attribute [local irreducible] geoLog

/-- Corollary 3 for both families in Theorem 1, with the resonant
obstruction for every strength and the original depth parameters. -/
theorem corollary_three_physical {t : ℝ} (ht : -3/5 ≤ t ∧ t ≤ 27/64) (M : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P : ℝ → ℝ → ℝ,
      Data P t e ∧ PrescribedStrength (metricLog P t e) ∧
      V P t e π 0 < -M ∧ U P t e (π/2) (π/2) < -M ∧
      ∀ᶠ n in atTop, Analytic₂ (General.V (geoLog P t e n)) ∧
        Analytic₂ (General.U (geoLog P t e n)) ∧ PrescribedStrength (geoLog P t e n) ∧
        General.V (geoLog P t e n) π 0 < -M ∧ General.U (geoLog P t e n) (π/2) (π/2) < -M := by
  filter_upwards [(theorem_one_physical ht).2 M] with e h
  obtain ⟨P,d,sm,v,u,H⟩ := h
  refine ⟨P,d,prescribed_of_realized sm,v,u,?_⟩
  filter_upwards [H] with n hn
  obtain ⟨va,ua,an,deep⟩ := hn
  exact ⟨va,ua,prescribed_of_realized an,deep⟩

end Gases
