module

public import Gases.InvariantClock

@[expose] public section
/-! The volume in direction-angle coordinates and a mechanical ergodicity
consequence on each torus. No cone-to-ergodicity theorem is assumed globally. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory
open scoped NNReal ContDiff

def density (F : ℝ → ℝ → ℝ) (k : ℝ) (N : ℕ) (x : Bundle N) :=
  multiplier F k (representative N x)

variable {N : ℕ} {Φ Ψ : ℝ → State → State}
  {F P : ℝ → ℝ → ℝ} {k t e : ℝ}

lemma density_proj (P : ℝ → ℝ → ℝ) (t e k : ℝ) (N : ℕ) (x : State) :
    density (metricLog P t e) k N (proj N x) = multiplier (metricLog P t e) k x :=
  (mult_deck P t e k).compatible (proj_rep _)

lemma density_cont (d : Data P t e) (k : ℝ) (N : ℕ) :
    Continuous (density (metricLog P t e) k N) := by
  apply (proj_quot N).continuous_iff.mpr
  rw [Function.comp_def,funext (density_proj P t e k N)]
  exact mult_cont (log_smooth d) _

lemma density_pos (F : ℝ → ℝ → ℝ) (hk : 0 < k) {N : ℕ} (x : Bundle N) :
    0 < density F k N x := by unfold density multiplier; positivity

theorem reverse_clock (d : Data P t e) (hk : 0 < k)
    (hg : CompleteFlow (vector (metricLog P t e) unitRate) Φ)
    (hm : CompleteFlow (vector (metricLog P t e) (physicalRate k)) Ψ)
    (x : Bundle N) :
    ∃ σ : ℝ → ℝ, (∀ s, HasDerivAt σ ((density (metricLog P t e) k N (descend N Φ s x))⁻¹) s) ∧
        ∀ s, descend N Φ s x = descend N Ψ (σ s) x := by
  let F := metricLog P t e
  let y := representative N x
  let γ := fun u => Φ u y
  let a := fun u => (multiplier F k (γ u))⁻¹
  let σ := fun s => ∫ u in (0:ℝ)..s, a u
  let v (u : ℝ) (z : State) := a u • vector F (physicalRate k) z
  have hF := log_smooth d
  obtain ⟨c,hc,hl⟩ := mult_below d hk
  have bound (u : ℝ) : ‖a u‖ ≤ c⁻¹ := by
    have := hc.trans_le (hl (γ u))
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr this)]
    simpa only [one_div] using! one_div_le_one_div_of_le hc (hl (γ u))
  obtain ⟨K,hK⟩ := ((deck_vector d (physicalRate k)).controlled
    (vector_smooth hF (physical_smooth _))).lip
  have lip (u : ℝ) : LipschitzWith (⟨c⁻¹,by positivity⟩ * K) (v u) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (v u p) (v u q) ≤ (c⁻¹ * (K : ℝ)) * dist p q
    rw [mul_assoc]
    exact (dist_smul_le _ _ _).trans (mul_le_mul (bound _) (hK.dist_le_mul _ _) dist_nonneg
      (by positivity))
  have g : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hg.motion y u).continuousAt
  have ha : Continuous a :=
    ((mult_cont hF k).comp g).inv₀ (fun u => (hc.trans_le (hl _)).ne')
  have dσ (s : ℝ) : HasDerivAt σ (a s) s :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have g₁ (u : ℝ) : HasDerivAt γ (v u (γ u)) u := by
    unfold v a
    rw [scaled_vector,inv_smul_smul₀ (hc.trans_le (hl _)).ne']
    exact hg.motion y u
  have g₂ (u : ℝ) : HasDerivAt (fun r => Ψ (σ r) y) (v u (Ψ (σ u) y)) u :=
    (hm.motion y (σ u)).scomp u (dσ u)
  have he : γ 0 = Ψ (σ 0) y := by simp [γ,hm.start,hg.start,σ]
  have eq := ODE_solution_unique_univ (s := fun _ => univ)
    (fun u => (lip u).lipschitzOnWith) (fun u => ⟨g₁ u,trivial⟩)
    (fun u => ⟨g₂ u,trivial⟩) he
  refine ⟨σ,fun s => ?_,fun s => congrArg (proj N) (congrFun eq s)⟩
  rw [descend,density_proj]
  exact dσ s

local instance circPos : Fact (0 < 2*π) := ⟨by positivity⟩

variable [Fact (0 < side N)]

theorem mechanical_clock (d : Data P t e) (hk : 0 < k)
    (hg : CompleteFlow (vector (metricLog P t e) unitRate) Φ)
    (hm : CompleteFlow (vector (metricLog P t e) (physicalRate k)) Ψ)
    {ν : Measure (Bundle N)} [IsFiniteMeasure ν]
    (hp : Dynamics.Preserves (Dynamics.weighted ν (density (metricLog P t e) k N))
      (descend N Φ)) :
    Dynamics.ClockChange (Dynamics.weighted ν (density (metricLog P t e) k N)) ν
      (descend N Φ) (descend N Ψ) := by
  have ag := action_descend (deck_vector d unitRate) hg N
  have am := action_descend (deck_vector d (physicalRate k)) hm N
  have hc := density_cont d k N
  exact ⟨ag.action,am.joint.measurable,
    Dynamics.preserves_clock ag am hc (density_pos _ hk) hp (reverse_clock d hk hg hm),
    ⟨_,hc.measurable.ennreal_ofReal,Filter.Eventually.of_forall
      (fun x => (ENNReal.ofReal_pos.mpr (density_pos _ hk x)).ne'),rfl⟩,
    descended_orbits d hk hg hm⟩

/-- The factor 2k in the density is constant, and the spatial part is A. -/
theorem mechanical_ergodic (d : Data P t e) (hk : 0 < k)
    (hg : CompleteFlow (vector (metricLog P t e) unitRate) Φ)
    (hm : CompleteFlow (vector (metricLog P t e) (physicalRate k)) Ψ)
    {ν : Measure (Bundle N)} [IsFiniteMeasure ν]
    (he : Dynamics.SetErgodic (Dynamics.weighted ν (density (metricLog P t e) k N))
        (descend N Φ)) : Dynamics.SetErgodic ν (descend N Ψ) :=
  (mechanical_clock d hk hg hm he.1).ergodic he

end Gases.Surface
