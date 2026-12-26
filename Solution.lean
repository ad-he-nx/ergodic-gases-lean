module

public import Gases.Models
public import Gases.New.CenterCorollary
public import Gases.New.Kinetic
public import PairSums

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

namespace ErgodicGases
section
open Gases Gases.Surface
open Gases.Approx (Analytic₂)

theorem two_particle_gases {t : ℝ} (ht : -3/5 ≤ t ∧ t ≤ 27/64) :
    (∀ x, AnalyticAt ℝ W x) ∧
    ∀ M : ℝ, ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P : ℝ → ℝ → ℝ,
      Data P t e ∧ General.Realized (metricLog P t e) ∧
      V P t e π 0 < -M ∧ U P t e (π/2) (π/2) < -M ∧
      ∃ F : ℕ → ℝ → ℝ → ℝ, ∀ᶠ n in atTop, Analytic₂ (General.V (F n)) ∧
        Analytic₂ (General.U (F n)) ∧ General.Realized (F n) ∧
        General.V (F n) π 0 < -M ∧ General.U (F n) (π/2) (π/2) < -M := by
  obtain ⟨hw,h⟩ := Gases.theorem_one_physical ht
  refine ⟨hw,fun M => ?_⟩
  filter_upwards [h M] with e he
  obtain ⟨P,hP,hF,hV,hU,hA⟩ := he
  exact ⟨P,hP,hF,hV,hU,Approx.geoLog P t e,hA⟩

theorem polynomial_bounds {u v t x y : ℝ} (ht : Param t)
    (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    f u u t = d u ∧ deriv (fun z => f z u t) u = u/3 ∧
    (1+u*v)^2/100 ≤ K u v t ∧
    deriv (fun z => f z v t) u * d u^2 - (u/3)*f u v t^2 = (v-u)*diagonalFactor u v t ∧
    (1-u*v)/20 ≤ diagonalFactor u v t ∧
    1/4 ≤ deriv (fun z => p z y t) x ∧ 1/4 ≤ deriv (fun z => p x z t) y := by
  have h : diagonalFactor u v t = Gases.B u v t := by
    simp [diagonalFactor, Gases.B, Certificate.Bcert, Certificate.b0, Certificate.b1, Certificate.base6]
    ring
  rw [h]
  exact Gases.lemma_two ht hu hv hx hy

theorem prescribed_momentum {F : ℝ → ℝ → ℝ} (h : General.Realized F) :
    CenterTheory.PrescribedStrength F := by
  exact CenterTheory.prescribed_of_realized h

end

section
open PairSums
variable {a m₁ m₂ m₃ : ℝ} {B : Plane →ₗ[ℝ] Triple}

theorem local_obstruction (ha : 0 < a) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hB : Frame m₁ m₂ m₃ B) (q : Triple) (E C : ℝ) {V₁ V₂ V₃ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ ∞ V₁) (hV₂ : ContDiff ℝ ∞ V₂) (hV₃ : ContDiff ℝ ∞ V₃) :
    ¬ Same 3 (fun X => pairJacobi E V₁ V₂ V₃ (q+B X)) C a ∧
    (Same 2 (fun X => pairJacobi E V₁ V₂ V₃ (q+B X)) C a → m₁ = m₂ ∧ m₂ = m₃) := by
  exact PairSums.local_obstruction ha h₁ h₂ h₃ hB q E C hV₁ hV₂ hV₃

theorem equal_mass_sharpness (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hB : Frame m₁ m₂ m₃ B) (ha : 0 < a) (hs : a < m₁/2) (C : ℝ) :
    (∃ V : ℝ → ℝ, ContDiff ℝ ∞ V ∧ Function.Periodic V (2*π) ∧ (∀ t, V (-t) = V t) ∧
      Through 2 (fun X => pairJacobi 0 V V V (B X)) C a ∧
      ¬ Same 3 (fun X => pairJacobi 0 V V V (B X)) C a) ↔ m₁ = m₂ ∧ m₂ = m₃ := by
  exact PairSums.sharp h₁ h₂ h₃ hB ha hs C

open PairSums.Tie

theorem global_obstruction {E : ℝ} {f g h : ℝ → ℝ}
    (hf : Profile f) (hg : Profile g) (hh : Profile h) (hp : Positive E f g h)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    (∀ x y z, particleLaplace m₁ m₂ m₃ (liftShape (logFactor E f g h)) x y z =
      massLaplacian m₁ m₂ m₃ (logFactor E f g h) (x-y) (z-y)) ∧
    deriv (deriv (periodIntegral (logFactor E f g h))) π < 0 ∧
    (∫ v in (0:ℝ)..2*π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) π v) < 0 ∧
    (∃ v ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) π v < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h π v) ∧
    (∃ u ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) u π < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h u π) ∧
    (∃ s ∈ Ioo 0 π, massLaplacian m₁ m₂ m₃ (logFactor E f g h) (-s) (π-s) < 0 ∧
      0 < curvature m₁ m₂ m₃ E f g h (-s) (π-s)) := by
  exact PairSums.Tie.global_obstruction hf hg hh hp h₁ h₂ h₃

end
end ErgodicGases

namespace ErgodicGases
open Gases Gases.RingGas Gases.RingGas.Maxwell Gases.RingGas.Scattering
open Metric ProbabilityTheory
variable {κ ε : ℝ} {n : ℕ}

theorem ring_equilibration (hk : Small κ) (he : 0 < ε) (hh : ε ≤ 1/2) :
    ∃ Φ : DynamicsFamily, RingDynamics κ Φ ∧
    EquilibriumLaw κ Φ ∧ (∃ μ, FixedPreparation κ Φ ε μ) ∧
    (∃ U : ∀ n : ℕ, Set (Gas n),
      (∀ᶠ n in atTop, ∀ [NeZero n], CubeRootPreparation κ Φ ε (U n)) ∧
      Predictions κ Φ (fun n => U n ∩ level κ n) window) ∧
    (∀ α ∈ Ioo (0:ℝ) 1, WindowPreparation κ Φ ε (Long.extent α) (Dyadic.bound α)) ∧
    WindowPreparation κ Φ ε Dyadic.endpoint Dyadic.error ∧ IsLUB (WindowExponents κ Φ) 1 := by
  refine ⟨fun _ [_] => physical hk, ?_, Maxwell.kinetic hk he hh⟩
  intro n inst
  refine ⟨?_,physical_action hk⟩
  intro p
  exact ⟨fun s => flow hk s p, (flow_complete hk).start p,
    motion_iff.mpr ((flow_complete hk).motion p),fun t => physical_cover hk t p⟩

end ErgodicGases
