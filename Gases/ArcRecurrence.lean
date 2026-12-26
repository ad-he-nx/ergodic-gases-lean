module

public import Gases.ArcBlocks
public import Gases.Control
public import Gases.FiberIteration
public import Gases.Gaps

@[expose] public section
/-! Recurrence to a compact block with a uniform local arc yields
arbitrarily long chains of returns. Pulling back the final arc produces
two uniformly long sides based at the initial point. -/
noncomputable section
namespace Gases.Surface
open Set Real ODE Metric Topology Filter MeasureTheory
open Returns (width width_pos)

namespace ArcBlocks

variable {P F : ℝ → ℝ → ℝ} {e t σ R c C r : ℝ}
    {Φ : ℝ → State → State} {p q : State} {N : ℕ}

lemma choose_index (hR : 0 < R) (hc : 0 < c) (C : ℝ) :
    ∃ i : ℕ, width i ≤ R ∧ width i ≤ c ∧ C ≤ (i:ℝ)+1 := by
  have h : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi,hj,hk⟩ := ((h.eventually (gt_mem_nhds hR)).and
    ((h.eventually (gt_mem_nhds hc)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)))).exists
  exact ⟨i,hi.le,hj.le,le_trans hk (le_add_of_nonneg_right zero_le_one)⟩

lemma block_of_linear (d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (dir : σ^2 = 1) (hq : q ∈ closedBall p r) {v w : State}
    (hv : ‖v‖ = 1) (pair : Opposite (metricLog P t e) Φ q v w σ)
    (h : LinearInput Φ q v σ) :
    ∃ i : ℕ, q ∈ block (metricLog P t e) Φ σ p r (width i) (width i) (i+1) := by
  obtain ⟨R,c,C,γ,V,ha,hr,_⟩ := stable_arc_C1 d g dir hv h
  have ho : OpenStays (metricLog P t e) Φ q v σ :=
    fun s hs he => pair.stable s hs he.le
  have h₀ : V 0 = v := (hr.der 0 (by simpa using! ha.radius.le)).unique
    ha.strict_tangent.hasDerivAt
  have hs : ArcStart (metricLog P t e) Φ σ q R c C :=
    ⟨ha.radius,ha.rate,ha.constant,v,γ,V,hv,pair.cv,ho,ha,hr,h₀⟩
  obtain ⟨i,hR,hc,hC⟩ := choose_index ha.radius ha.rate C
  exact ⟨i,mem_of_start g hq hs (width_pos i) hR hc hC⟩

lemma chain (g : GeometricConclusions F Φ) {B : Set State}
    {x : Bundle N} (hq : q ∈ B) (hp : proj N q = x)
    (h : ∀ M : ℕ, ∃ n ≥ M, descend N Φ (σ*n) x ∈ proj N '' B) :
    ∃ y : ℕ → State, y 0 = q ∧ (∀ i, y i ∈ B) ∧
      ∀ i, ∃ T : ℝ, 1 ≤ T ∧ proj N (Φ (σ*T) (y i)) = proj N (y (i+1)) := by
  let ψ := fun n : ℕ => descend N Φ (σ*n) x
  have ex (M : ℕ) : ∃ z : ℕ × State, M ≤ z.1 ∧ z.2 ∈ B ∧ proj N z.2 = ψ z.1 := by
    obtain ⟨n,hn,p,hm,he⟩ := h M
    exact ⟨(n,p),hn,hm,he⟩
  let step := fun z : ℕ × State => (ex (z.1+1)).choose
  let a := fun i : ℕ => step^[i] (0,q)
  have he (i : ℕ) : (a i).1+1 ≤ (a (i+1)).1 ∧
      (a (i+1)).2 ∈ B ∧ proj N (a (i+1)).2 = ψ (a (i+1)).1 := by
    unfold a
    rw [Function.iterate_succ_apply']
    exact (ex _).choose_spec
  have hm (i : ℕ) : (a i).2 ∈ B ∧ proj N (a i).2 = ψ (a i).1 := by
    cases i with
    | zero =>
      change q ∈ B ∧ proj N q = descend N Φ (σ*(0:ℕ)) x
      rw [Nat.cast_zero,mul_zero,(g.action N).start]
      exact ⟨hq,hp⟩
    | succ i => exact (he i).2
  refine ⟨fun i => (a i).2,rfl,fun i => (hm i).1,fun i => ?_⟩
  refine ⟨((a (i+1)).1:ℝ) - (a i).1,?_,?_⟩
  · have H : ((a i).1:ℝ) + 1 ≤ (a (i+1)).1 := by exact_mod_cast (he i).1
    linarith
  · rw [← proj_flow g.periods g.flow.toCompleteFlow,(hm i).2,(hm (i+1)).2]
    unfold ψ
    rw [(g.action N).action,mul_sub,sub_add_cancel]

end ArcBlocks

variable {P : ℝ → ℝ → ℝ} {e t σ k h α ε r : ℝ}
    {Φ : ℝ → State → State} {p : State} {N : ℕ}

local instance : Fact (0 < 2*π) := ⟨by positivity⟩

theorem typical_pushed_pairs [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : GeometricConclusions (metricLog P t e) Φ)
    (a : Narrow (metricLog P t e) Φ p h α ε r) (dir : σ^2 = 1) :
    ∀ᵐ x ∂geoVolume (metricLog P t e) k N, ∀ q : State, proj N q = x →
      q ∈ closedBall p (r/2) → PushedPair (metricLog P t e) Φ p σ h r (α*(r/2)) q := by
  let F := metricLog P t e
  haveI : IsFiniteMeasure (geoVolume F k N) :=
    Dynamics.weighted_finite (density_cont d k N) (density_pos _ hk)
  let B (i : ℕ) := ArcBlocks.block F Φ σ p (r/2) (width i) (width i) (i+1)
  have hc (i : ℕ) : MeasurableSet (proj N '' B i) :=
    ((ArcBlocks.compact g σ p (r/2) (width i) (width i) (i+1)).image (proj_cont N)).measurableSet
  have H (i : ℕ) := Returns.frequency (g.preserves N k hk σ) (hc i)
  filter_upwards [typical_control d hk g dir,ae_all_iff.mpr H] with x hx hr q hq hq'
  have ho : x ∈ exterior F N := by
    rw [← hq]
    apply (g.preimage N q).mpr
    have H := a.window q (closedBall_subset_closedBall (half_lt_self a.radius).le hq')
      σ dir 0 (left_mem_Icc.mpr a.width.1.le)
    rw [orbitK,mul_zero,g.flow.start] at H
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

end Gases.Surface
