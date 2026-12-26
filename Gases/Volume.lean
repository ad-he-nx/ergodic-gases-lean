module

public import Gases.Liouville
public import Gases.Domain

@[expose] public section
/-! Preservation of the torus volumes. The geodesic density in lifted
coordinates is 2k A. The mechanical density is constant. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory
open scoped ENNReal

def geoVolume (F : ℝ → ℝ → ℝ) (k : ℝ) (N : ℕ) :=
  Dynamics.weighted (flat N) (density F k N)

variable {N : ℕ} {Φ Ψ : ℝ → State → State} {P : ℝ → ℝ → ℝ} {e t k : ℝ}

lemma flat_integral {H : Bundle N → ℝ} (hc : Continuous H) :
    (∫ x, H x ∂flat N) = ∫ y in box N, H (proj N y) ∂spaceVol :=
  integral_map (proj_cont N).measurable.aemeasurable hc.aestronglyMeasurable

lemma geo_integral (d : Data P t e) (hk : 0 < k) {H : Bundle N → ℝ} (hc : Continuous H) :
    (∫ x, H x ∂geoVolume (metricLog P t e) k N) =
    ∫ y in box N, multiplier (metricLog P t e) k y * H (proj N y) ∂spaceVol := by
  have b := density_cont d k N
  rw [geoVolume,Dynamics.weighted,integral_withDensity_eq_integral_toReal_smul
    b.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _ hk _).le,smul_eq_mul]
  rw [flat_integral (show Continuous (fun x => density (metricLog P t e) k N x * H x) from b.mul hc)]
  simp only [density_proj]

lemma flow_inj {f : State → State} (g : CompleteFlow f Φ) (s : ℝ) : Function.Injective (Φ s) := by
  intro p q eq
  have := congrArg (Φ (-s)) eq
  rwa [g.action,g.action,neg_add_cancel,g.start,g.start] at this

local instance volumeCircPos : Fact (0 < 2*π) := ⟨by positivity⟩

variable [Fact (0 < side N)]

theorem geo_preserves (d : Data P t e) (hk : 0 < k)
    (g : TangentFlow (vector (metricLog P t e) unitRate) Φ) :
    Dynamics.Preserves (geoVolume (metricLog P t e) k N) (descend N Φ) := by
  let F := metricLog P t e
  haveI : IsFiniteMeasure (geoVolume (metricLog P t e) k N) :=
    Dynamics.weighted_finite (density_cont d k N) (density_pos _ hk)
  have D := deck_vector d unitRate
  have act := action_descend D g.toCompleteFlow N
  intro s
  have hs := Dynamics.TorusAction.atTime act s
  refine ⟨hs.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro H
  rw [integral_map hs.measurable.aemeasurable H.continuous.aestronglyMeasurable,
    geo_integral d hk (H := fun p => H (descend N Φ s p)) (H.continuous.comp hs),
    geo_integral d hk H.continuous]
  let B (p : Bundle N) := density (metricLog P t e) k N p * H p
  have eq := domain_integral N D g.toCompleteFlow s B
  rw [integral_image_eq_integral_abs_det_fderiv_smul spaceVol (box_meas N)
    (fun p _ => (g.diff s p).hasFDerivAt.hasFDerivWithinAt)
    (flow_inj g.toCompleteFlow s).injOn] at eq
  simp only [B,density_proj,smul_eq_mul] at eq
  refine Eq.trans ?_ eq
  apply setIntegral_congr_fun (box_meas N)
  intro p _
  dsimp only
  rw [proj_flow D g.toCompleteFlow,multiplier,multiplier,← liouville (log_smooth d) g p s]
  ring

theorem physical_preserves (d : Data P t e) (hk : 0 < k)
    (g : TangentFlow (vector (metricLog P t e) unitRate) Φ)
    (hm : CompleteFlow (vector (metricLog P t e) (physicalRate k)) Ψ) :
    Dynamics.Preserves (flat N) (descend N Ψ) :=
  (mechanical_clock d hk g.toCompleteFlow hm (geo_preserves d hk g)).invariant

end Gases.Surface
