module

public import Gases.Blocks
public import Gases.StableCone

@[expose] public section
/-! Uniform growth estimates starting near an arbitrary point of a
typical orbit. -/
noncomputable section
namespace Gases.BG
open Set Real Topology MeasureTheory Filter Surface Returns

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {Φ : ℝ → X → X}
    {K : X → ℝ} {σ : ℝ}

lemma shifted_field {k J D : ℝ → ℝ} (f : ∀ s, Field k J D s) (a s : ℝ) :
    Field (fun r => k (a+r)) (fun r => J (a+r)) (fun r => D (a+r)) s := by
  have H := f (a+s)
  exact ⟨H.1.comp_const_add a,H.2.comp_const_add a⟩

lemma rates_shift {k J D : ℝ → ℝ} {c a b : ℝ}
    (h : Rates (fun r => k (a+r)) c) (f : ∀ s, Field k J D s) (hb : a+2 ≤ b) (hi : k b ≤ 0) :
    exp (c*(b-a)) * (J a*D a) ≤ J b*D b ∧ exp (-(c*(b-a))) * (J a*D a) ≤ J b*D b := by
  have H := h _ _ (shifted_field f a) (b-a) (by linarith) (by simpa only [add_sub_cancel] using! hi)
  simpa only [add_zero,add_sub_cancel] using! H

theorem regular_schedule (act : TorusAction Φ) (pres : MeasurePreserving (Φ σ) μ μ)
    (hc : Continuous K)
    (caps : ∀ x a b, CapSegments (fun s => K (Φ (σ*s) x)) a b) :
    ∀ᵐ x ∂μ, K x < 0 → ∃ h c S, Regular (fun s => K (Φ (σ*s) x)) h c S := by
  have f (i : ℕ) := repeated pres (window_closed act hc σ (width i)).measurableSet
  filter_upwards [ae_all_iff.mpr f] with x hx ho
  obtain ⟨i,hi⟩ := in_window act hc ho σ
  obtain ⟨l,hl,hr⟩ := hx i hi
  let S := fun j : ℕ => (Φ σ)^[j] x ∈ block (Φ σ) (window Φ K σ (width i)) l
  have p := width_pos i
  have s := width_le i
  have v := width_pos l
  refine ⟨width i,width i*width i*width l,S,p,s,by positivity,hl,hr,?_,?_⟩
  · intro j hj
    exact slide act hj.1
  intro j hj J D eq b hb hi'
  let y := (Φ σ)^[j] x
  have co : Continuous (fun r => K (Φ (σ*r) y)) :=
    hc.comp (act.joint.comp ((continuous_const.mul continuous_id).prodMk continuous_const))
  have kk : K (Φ (σ*0) y) ≤ 0 :=
    (hj.1 0 (left_mem_Icc.mpr p.le)).trans (neg_nonpos.mpr p.le)
  have rt : Rates (fun r => K (Φ (σ*r) y)) (width i * width i * width l) :=
    rates_of_visits p s v kk co (caps y) (fun _ h => slide act h) hj.2
  have E : (fun r => K (Φ (σ*r) y)) = fun r => K (Φ (σ*(j+r)) x) := by
    funext r
    simp only [y,step_iterate act,act.action,mul_add,add_comm]
  rw [E] at rt
  exact rates_shift rt eq hb hi'

end Gases.BG

namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
variable {N : ℕ} {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ k : ℝ}

local instance lyapCirc2 : Fact (0 < 2*π) := ⟨by positivity⟩

lemma orbit_caps (d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (N : ℕ) (dir : σ^2 = 1) (x : Bundle N) (a b : ℝ) :
    BG.CapSegments (fun s => gaussianOn (metricLog P t e) N (descend N Φ (σ*s) x)) a b := by
  obtain ⟨p,rfl⟩ := proj_onto N x
  simp only [orbit_proj d g]
  exact crossing_segments d (actual_geo g.smooth g.flow.toCompleteFlow p dir) a b

theorem typical_rates [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : GeometricConclusions (metricLog P t e) Φ) (dir : σ^2 = 1) :
    ∀ᵐ x ∂geoVolume (metricLog P t e) k N, x ∈ exterior (metricLog P t e) N →
      ∀ p : State, proj N p = x → ∃ h c S, BG.Regular (orbitK (metricLog P t e) Φ p σ) h c S := by
  haveI : IsFiniteMeasure (geoVolume (metricLog P t e) k N) :=
    Dynamics.weighted_finite (density_cont d k N) (density_pos _ hk)
  filter_upwards [BG.regular_schedule (g.action N) (g.preserves N k hk σ)
    (gaussianOn_cont d N) (orbit_caps d g N dir)] with x hx ho p hp
  subst x
  rw [gaussian_proj d] at hx
  have hr := hx ((g.preimage N p).mp ho)
  simpa only [orbit_proj d g] using! hr

end Gases.Surface
