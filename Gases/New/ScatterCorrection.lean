module

public import Gases.New.ScatterDriverLip
public import Gases.New.WindingImplicit

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

namespace Data

def tag (p : ℝ × ℝ) : Particle := ((p.1:Angle),p.2)
variable (h : Data κ ε)

def displacement (p : ℝ × ℝ) := rescale h.d (tag p)
def impulse (p : ℝ × ℝ) := rescale (R (h.F h.d)) (tag p)
def source (p : ℝ × ℝ) := rescale (h.F h.d) (tag p)

lemma phase_tag (p : ℝ × ℝ) (z : ℝ × Unit) :
    (phaseLift (p,h.displacement p) z : Angle) = X h.d (2*τ z) (tag p) := by
  change ((p.1 + 2*τ z*p.2 + exp (-τ z) * rescale h.d (tag p) z : ℝ) : Angle) = _
  rw [rescale_eq,←mul_assoc (exp (-τ z)),←exp_add,show -τ z + -τ z = -(2*τ z) by ring,
    AddCircle.coe_add,AddCircle.coe_add]
  rfl

variable {h} {H : Input → Line}

lemma Represents.source (g : h.Represents H) (p : ℝ × ℝ) :
    H (p,h.displacement p) = h.source p := by
  ext z
  rw [g,Data.source,rescale_eq]
  change _ = exp (-τ z) * (exp (2*τ z) *
    field (freeLaw ε 0) κ (X h.d (2*τ z)) (X h.d (2*τ z) (tag p)))
  rw [electric,h.phase_tag,←mul_assoc (exp (-τ z)),←exp_add,show -τ z+2*τ z = τ z by ring]

lemma Represents.impulse (g : h.Represents H) (p : ℝ × ℝ) :
    twice (H (p,h.displacement p)) = h.impulse p := by
  rw [g.source]
  exact A_rescale _ _

lemma Represents.fixed (g : h.Represents H) (p : ℝ × ℝ) :
    recover H (p,h.displacement p) = h.displacement p := by
  rw [recover,g.impulse]
  have he := A_rescale (R (h.F h.d)) (tag p)
  rw [h.eq] at he
  exact he
variable (h)
def U (p : ℝ × ℝ) : ℝ × ℝ := (h.displacement p (0,()),-h.impulse p (0,()))

lemma U_eq (p : ℝ × ℝ) :
    h.U p = (h.d (0,tag p), -R (h.F h.d) (0,tag p)) := by
  simp [U,displacement,impulse,rescale_eq,τ]

lemma U_target (x v : ℝ) :
    h.profile 0 ((x:Angle),v) =
      (((x+(h.U (x,v)).1:ℝ):Angle),v+(h.U (x,v)).2) := by
  simp [h.U_eq,profile,X,shear,V,tag,sub_eq_add_neg]

lemma U_periodic (x v : ℝ) : h.U (x+2*π,v) = h.U (x,v) := by
  rw [h.U_eq,h.U_eq,show tag (x+2*π,v) = tag (x,v) by
    simp [tag]]

lemma U_vel (p : ℝ × ℝ) : |(h.U p).2| ≤ κ*ε := by
  rw [h.U_eq]
  simp only [abs_neg]
  exact ((R (h.F h.d)).norm_coe_le_norm _).trans ((R_norm _).trans h.force_norm)

lemma U_smooth : ContDiff ℝ ∞ h.U := by
  obtain ⟨H,hs,g⟩ := h.smooth_electric
  have hc : ContDiff ℝ ∞ (recover H) :=
    twice.contDiff.comp (twice.contDiff.comp hs)
  have hd := smooth_fixed _ hc g.contract h.displacement g.fixed
  have hi : ContDiff ℝ ∞ h.impulse := by
    rw [←funext g.impulse]
    exact twice.contDiff.comp (hs.comp (contDiff_id.prodMk hd))
  let ev : Line →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ (0,())
  exact (ev.contDiff.comp hd).prodMk (ev.contDiff.comp hi).neg
lemma U_lip : LipschitzWith (1/2) h.U := by
  obtain ⟨H,_,g⟩ := h.smooth_electric
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have ha := g.bound (p,h.displacement p) (q,h.displacement q)
  have hb := twice_dist (H (p,h.displacement p)) (H (q,h.displacement q))
  rw [g.impulse,g.impulse] at hb
  have hc := twice_dist (twice (H (p,h.displacement p))) (twice (H (q,h.displacement q)))
  change dist (recover H (p,h.displacement p)) (recover H (q,h.displacement q)) ≤ _ at hc
  rw [g.fixed,g.fixed,g.impulse,g.impulse] at hc
  have he : 0 ≤ dist p q := dist_nonneg
  rw [U,U,Prod.dist_eq,dist_neg_neg]
  push_cast
  apply max_le
  · apply (BoundedContinuousFunction.dist_coe_le_dist (0,())).trans
    linarith
  · apply (BoundedContinuousFunction.dist_coe_le_dist (0,())).trans
    linarith

end Data
end Gases.RingGas.Scattering

