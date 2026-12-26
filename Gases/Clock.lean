module

public import Gases.Trajectories
public import Gases.Reduction

@[expose] public section
/-! The exact change of time from the mechanical trajectory to the unit
geodesic trajectory on the cover. The speed is bounded away from zero. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE MeasureTheory
open scoped NNReal ContDiff

def multiplier (F : ℝ → ℝ → ℝ) (k : ℝ) (p : State) := 2*k*exp (2 * asMap F p.1)
def clock (F : ℝ → ℝ → ℝ) (k : ℝ) (γ : Trajectory) (s : ℝ) :=
  ∫ u in (0:ℝ)..s, multiplier F k (γ u)

variable {F P : ℝ → ℝ → ℝ} {k t e : ℝ} {Φ Ψ : ℝ → State → State}

lemma mult_cont (h : Smooth₂ F) (k : ℝ) : Continuous (multiplier F k) :=
  continuous_const.mul (continuous_exp.comp (continuous_const.mul
    ((show Continuous (asMap F) from h.continuous).comp continuous_fst)))

lemma mult_deck (P : ℝ → ℝ → ℝ) (t e k : ℝ) : Deck (multiplier (metricLog P t e) k) := by
  constructor <;> intro p <;> simp only [multiplier,Prod.fst_add,log_x P t e _,log_y P t e _,add_zero]

lemma mult_below (d : Data P t e) (hk : 0 < k) :
    ∃ c > (0:ℝ), ∀ p, c ≤ multiplier (metricLog P t e) k p := by
  have I : IsCompact (Icc 0 (2*π)) := isCompact_Icc
  have ne : (Icc 0 (2*π)).Nonempty := nonempty_Icc.mpr (by positivity)
  obtain ⟨p,_,hp⟩ := ((I.prod I).prod I).exists_isMinOn ((ne.prod ne).prod ne)
    (mult_cont (log_smooth d) k).continuousOn
  refine ⟨_,show 0 < multiplier (metricLog P t e) k p from by unfold multiplier; positivity,?_⟩
  intro z
  obtain ⟨q,hq,eq⟩ := (mult_deck P t e k).representative z
  exact (hp hq).trans_eq eq

lemma scaled_vector (F : ℝ → ℝ → ℝ) (k : ℝ) (p : State) :
    vector F (physicalRate k) p = multiplier F k p • vector F unitRate p := by
  have e : physicalRate k (asMap F p.1) = multiplier F k p * unitRate (asMap F p.1) := by
    rw [physicalRate,multiplier,unitRate,mul_assoc (2*k),← Real.exp_add,two_mul (asMap F p.1),add_neg_cancel_right]
  simp only [vector,e,Prod.smul_mk,smul_eq_mul,mul_assoc]

lemma clock_deriv (hf : Smooth₂ F) (k : ℝ) {γ : Trajectory} (hg : Continuous γ) (s : ℝ) :
    HasDerivAt (clock F k γ) (multiplier F k (γ s)) s := by
  have h := (mult_cont hf k).comp hg
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem clock_identity (d : Data P t e)
    (hg : CompleteFlow (vector (metricLog P t e) unitRate) Φ)
    (hm : CompleteFlow (vector (metricLog P t e) (physicalRate k)) Ψ)
    (x : State) (s : ℝ) :
    Ψ s x = Φ (clock (metricLog P t e) k (fun u => Ψ u x) s) x := by
  let F := metricLog P t e
  let γ := fun u => Ψ u x
  let τ := clock F k γ
  let v (u : ℝ) (y : State) := multiplier F k (γ u) • vector F unitRate y
  have hF := log_smooth d
  obtain ⟨B,hB⟩ := (mult_deck P t e k).bounded (mult_cont hF _)
  obtain ⟨K,hK⟩ := ((deck_vector d unitRate).controlled (vector_smooth hF unit_smooth)).lip
  have lip (u : ℝ) : LipschitzWith (B*K) (v u) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [NNReal.coe_mul,mul_assoc]
    exact (dist_smul_le _ _ _).trans (mul_le_mul (hB _) (hK.dist_le_mul _ _) dist_nonneg
      (NNReal.coe_nonneg _))
  have g : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hm.motion x u).continuousAt
  have g₁ (u : ℝ) : HasDerivAt γ (v u (γ u)) u := by
    unfold v
    rw [← scaled_vector]
    exact hm.motion x u
  have g₂ (u : ℝ) : HasDerivAt (fun r => Φ (τ r) x) (v u (Φ (τ u) x)) u :=
    (hg.motion x (τ u)).scomp u (clock_deriv hF k g u)
  have he : γ 0 = Φ (τ 0) x := by simp [γ,hm.start,hg.start,τ,clock]
  exact congrFun (ODE_solution_unique_univ (s := fun _ => univ)
    (fun u => (lip u).lipschitzOnWith) (fun u => ⟨g₁ u,trivial⟩)
    (fun u => ⟨g₂ u,trivial⟩) he) s

theorem orbit_clock (d : Data P t e) (hk : 0 < k)
    (hg : CompleteFlow (vector (metricLog P t e) unitRate) Φ)
    (hm : CompleteFlow (vector (metricLog P t e) (physicalRate k)) Ψ)
    (x : State) : ∃ τ : ℝ → ℝ, Differentiable ℝ τ ∧ (∃ c > (0:ℝ), ∀ s, c ≤ deriv τ s) ∧
        Function.Surjective τ ∧ ∀ s, Ψ s x = Φ (τ s) x := by
  let τ := clock (metricLog P t e) k (fun u => Ψ u x)
  have g : Continuous (fun u => Ψ u x) :=
    continuous_iff_continuousAt.mpr fun u => (hm.motion x u).continuousAt
  have hd : Differentiable ℝ τ := fun s => (clock_deriv (log_smooth d) k g s).differentiableAt
  obtain ⟨c,hc,hl⟩ := mult_below d hk
  have bound (s : ℝ) : c ≤ deriv τ s :=
    (hl _).trans_eq (clock_deriv (log_smooth d) k g s).deriv.symm
  exact ⟨τ,hd,⟨c,hc,bound⟩,Dynamics.clock_onto hd hc bound,clock_identity d hg hm x⟩

end Gases.Surface
