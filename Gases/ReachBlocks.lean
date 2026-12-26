module

public import Gases.Covers
public import Gases.ACReturn

@[expose] public section
/-! The countably many local Lipschitz estimates cover every
exponentially tracking pair based at a typical exterior point. -/
noncomputable section
namespace Gases.AC
open MeasureTheory Set Real Topology Filter Surface Pole ODE Metric
open Returns (width width_pos)
open scoped ENNReal NNReal

variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ ε B k : ℝ}
  {p v w : State} {N : ℕ}

local instance reachCirc : Fact (0 < 2*π) := ⟨by positivity⟩

theorem covering [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : GeometricConclusions (metricLog P t e) Φ) (dir : σ^2 = 1) :
    ∃ R : ℕ → ℕ → Relation, (∀ i j, ∃ C, 1 ≤ C ∧ Controlled (R i j) C) ∧
      ∀ A : ℕ → ℕ → State → Prop, (∀ i j, ∀ᵐ u ∂spaceVol, A i j u) →
        ∀ᵐ x ∂geoVolume (metricLog P t e) k N, x ∈ exterior (metricLog P t e) N →
          Covers Φ σ N R A x := by
  have H (i j : ℕ) := reach_control g dir (width_pos i) (show 1 ≤ (j:ℝ)+1 by simp)
  choose r C hr hc h using H
  refine ⟨fun i j x y => Ready (metricLog P t e) Φ σ (width i) (j+1) x ∧
      Reach Φ σ (width i) (r i j) x y,fun i j => ⟨C i j,hc i j,h i j⟩,?_⟩
  intro A hA
  have ev (i j) := every_iterate (N := N) g hk σ (hA i j)
  have f (i) := ae_all_iff.mpr (ev i)
  filter_upwards [returns_ready d hk g dir,ae_all_iff.mpr f] with x hx ox ho p hp y hy
  obtain ⟨i,hi⟩ := late_reach (N := N) g hy
  obtain ⟨j,hj⟩ := hx ho i
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hi (r i j) (hr i j))
  obtain ⟨n,nt,q,eq,hq⟩ := hj T
  have eq' : proj N q = proj N (Φ (σ*n) p) := by
    rw [eq,← hp,proj_flow g.periods g.flow.toCompleteFlow]
  have hw : q-Φ (σ*n) p ∈ Surface.lattice N :=
    (proj_sub N _ _).trans (sub_eq_zero.mpr eq')
  let w : Surface.lattice N := ⟨_,hw⟩
  have e : transfer Φ σ n w p = q := add_sub_cancel _ _
  refine ⟨i,j,n,w,min (r i j) 1,lt_min (hr i j) one_pos,?_,?_⟩
  · rw [e]
    exact ox i j n q eq
  · intro θ hθ
    exact ⟨e.symm ▸ hq,hT n nt w w.property θ hθ⟩

end Gases.AC
