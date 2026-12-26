module

public import Gases.AdaptArcBlocks
public import Gases.AdaptControl
public import Gases.AdaptFiberIteration
public import Gases.Gaps

@[expose] public section
/-! Recurrence to a compact block with a uniform local arc yields
arbitrarily long chains of returns. Pulling back the final arc produces
two uniformly long sides based at the initial point. -/
noncomputable section
namespace Gases.Adaptive
open Surface Set Real ODE Metric Topology Filter MeasureTheory
open Returns (width width_pos)

variable [Mask]

namespace ArcBlocks

variable {P F : ℝ → ℝ → ℝ} {e t σ R c C r : ℝ}
    {Φ : ℝ → State → State} {p q : State} {N : ℕ}

lemma block_of_linear (d : General.Symmetric F) (g : Geo F Φ)
    (dir : σ^2 = 1) (hq : q ∈ closedBall p r) {v w : State}
    (hv : ‖v‖ = 1) (pair : Opposite F Φ q v w σ)
    (h : LinearInput Φ q v σ) :
    ∃ i : ℕ, q ∈ block F Φ σ p r (width i) (width i) (i+1) := by
  obtain ⟨R,c,C,γ,V,ha,hr,_⟩ := stable_arc_C1 d g dir hv h
  have ho : OpenStays F Φ q v σ :=
    fun s hs he => pair.stable s hs he
  have h₀ : V 0 = v := (hr.der 0 (by simpa using! ha.radius.le)).unique
    ha.strict_tangent.hasDerivAt
  have hs : ArcStart F Φ σ q R c C :=
    ⟨ha.radius,ha.rate,ha.constant,v,γ,V,hv,pair.cv,ho,ha,hr,h₀⟩
  obtain ⟨i,hR,hc,hC⟩ := choose_index ha.radius ha.rate C
  exact ⟨i,mem_of_start g hq hs (width_pos i) hR hc hC⟩

end ArcBlocks

variable {F : ℝ → ℝ → ℝ} {e t σ k h α ε r : ℝ}
    {Φ : ℝ → State → State} {p : State} {N : ℕ}

local instance : Fact (0 < 2*π) := ⟨by positivity⟩

theorem typical_pushed_pairs [Fact (0 < side N)] (d : General.Symmetric F) (hk : 0 < k)
    (g : Geo F Φ)
    (a : Narrow F Φ p h α ε r) (dir : σ^2 = 1) :
    ∀ᵐ x ∂geoVolume F k N, ∀ q : State, proj N q = x →
      q ∈ closedBall p (r/2) → PushedPair F Φ p σ h r (α*(r/2)) q := by
  haveI : IsFiniteMeasure (geoVolume F k N) :=
    Dynamics.weighted_finite (General.density_cont d k N) (density_pos _ hk)
  let B (i : ℕ) := ArcBlocks.block F Φ σ p (r/2) (width i) (width i) (i+1)
  have hc (i : ℕ) : MeasurableSet (proj N '' B i) :=
    ((ArcBlocks.compact g σ p (r/2) (width i) (width i) (i+1) (openStays_closed g σ)).image (proj_cont N)).measurableSet
  have H (i : ℕ) := Returns.frequency (g.preserves N k hk σ) (hc i)
  filter_upwards [typical_control d hk g dir,ae_all_iff.mpr H] with x hx hr q hq hq'
  have ho : x ∈ sectionOn F N := by
    rw [← hq]
    apply (g.preimage N q).mpr
    have H := a.window q (closedBall_subset_closedBall (half_lt_self a.radius).le hq')
      σ dir 0 (left_mem_Icc.mpr a.width.1.le)
    rw [orbitU,mul_zero,g.flow.start] at H
    exact H.trans_lt (neg_lt_zero.mpr a.width.1)
  obtain ⟨v,w,hv,pair,inp,_⟩ := hx ho q hq
  obtain ⟨i,hi⟩ := ArcBlocks.block_of_linear d g dir hq' hv pair inp
  have mem : x ∈ proj N '' B i := ⟨q,hi,hq⟩
  obtain ⟨b,hb,hf⟩ := hr i mem
  have hits (M : ℕ) : ∃ n ≥ M, descend N Φ (σ*n) x ∈ proj N '' B i := by
    obtain ⟨n,hn,he⟩ := Returns.late_visit hb hf M
    rw [Returns.step_iterate (g.action N)] at he
    exact ⟨n,hn,he⟩
  obtain ⟨y,hy,hy',steps⟩ := ArcBlocks.chain g hi hq hits
  have hC : 0 < (i:ℝ)+1 := by positivity
  have hy'' (j : ℕ) := ArcBlocks.recover (width_pos i) (width_pos i) hC (hy' j)
  obtain ⟨m,hm⟩ := uniform_pushed_pairs (N := N) d g a dir
    (half_pos (width_pos i)) (width_pos i) hC
  rw [← hy]
  exact hm m le_rfl y (fun j _ => (hy'' j).1) (fun j _ => steps j) (hy'' m).2

end Gases.Adaptive
