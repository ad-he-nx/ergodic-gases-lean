module

public import Gases.CompactReady
public import Gases.ProjectNull

@[expose] public section
/-! Recurrence to a uniform block at any prescribed loss of exponent. -/
noncomputable section
namespace Gases.AC
open MeasureTheory Set Real Topology Filter Surface Pole ODE Metric
open Returns (width width_pos)
open scoped ENNReal NNReal

variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ ε B k : ℝ}
  {p v w : State} {N : ℕ}

local instance retCirc : Fact (0 < 2*π) := ⟨by positivity⟩

def ReturnsReady (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (σ : ℝ) (x : Bundle N) :=
  ∀ i : ℕ, ∃ j : ℕ, ∀ T : ℕ, ∃ n ≥ T, ∃ q : State, proj N q = descend N Φ (σ*n) x ∧
    Ready F Φ σ (width i) (j+1) q

lemma returns_ready [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : GeometricConclusions (metricLog P t e) Φ) (dir : σ^2 = 1) :
    ∀ᵐ x ∂geoVolume (metricLog P t e) k N, x ∈ exterior (metricLog P t e) N →
      ReturnsReady (metricLog P t e) Φ σ x := by
  let F := metricLog P t e
  haveI : IsFiniteMeasure (geoVolume F k N) :=
    Dynamics.weighted_finite (density_cont d k N) (density_pos _ hk)
  let A (i j m : ℕ) := proj N '' (closedBall (0:State) m ∩ {q | Ready F Φ σ (width i) (j+1) q})
  have H (i j m : ℕ) : MeasurableSet (A i j m) :=
    ((compact_ready g dir (show 1 ≤ (j:ℝ)+1 by simp) (width i)
      (isCompact_closedBall (0:State) (m:ℝ))).image (proj_cont N)).measurableSet
  have r (i j m : ℕ) := Returns.frequency (g.preserves N k hk σ) (H i j m)
  have f (i j : ℕ) := ae_all_iff.mpr (r i j)
  have l (i : ℕ) := ae_all_iff.mpr (f i)
  filter_upwards [typical_control d hk g dir,ae_all_iff.mpr l] with x hx hret ho i
  obtain ⟨p,hp⟩ := proj_onto N x
  obtain ⟨v,w,_,pair,_,tr⟩ := hx ho p hp
  obtain ⟨j,hj⟩ := ready_exists g pair tr (width_pos i)
  obtain ⟨m,hm⟩ := exists_nat_gt ‖p‖
  have mem : x ∈ A i j m := ⟨p,⟨by simpa [mem_closedBall] using! hm.le,hj⟩,hp⟩
  obtain ⟨a,ha,hh⟩ := hret i j m mem
  refine ⟨j,fun T => ?_⟩
  obtain ⟨n,nt,hn⟩ := Returns.late_visit ha hh T
  rw [Returns.step_iterate (g.action N)] at hn
  obtain ⟨q,⟨_,hq⟩,e⟩ := hn
  exact ⟨n,nt,q,e,hq⟩

end Gases.AC
