module

public import Gases.New.ScatterDriver

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

namespace Data

lemma phaseLift_bound (p q : Input) (z : ℝ × Unit) :
    exp (-τ z) * |phaseLift p z - phaseLift q z| ≤ 2*dist p.1 q.1 + dist p.2 q.2 := by
  have ht := τ_nonneg z
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have he' : exp (-τ z) * (1+2*τ z) ≤ 2 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (τ z)]
  have ha : |p.1.1-q.1.1| ≤ dist p.1 q.1 := by rw [←Real.dist_eq,Prod.dist_eq];exact le_max_left _ _
  have hb : |p.1.2-q.1.2| ≤ dist p.1 q.1 := by rw [←Real.dist_eq,Prod.dist_eq];exact le_max_right _ _
  have hc : |p.2 z-q.2 z| ≤ dist p.2 q.2 := by
    rw [←Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  unfold phaseLift
  rw [add_sub_add_comm,add_sub_add_comm,←mul_sub,←mul_sub]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (exp_pos _).le).trans
  rw [mul_add]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (exp_pos _).le).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*τ z by positivity)]
    apply (mul_le_mul_of_nonneg_left
      (add_le_add ha (mul_le_mul_of_nonneg_left hb (by positivity))) (exp_pos _).le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right he' (show 0 ≤ dist p.1 q.1 from dist_nonneg))
    exact le_of_eq (by ring)
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (by positivity) he).trans
      ((mul_le_of_le_one_left (abs_nonneg _) he).trans hc)
variable {h : Data κ ε} {H : Input → Line}
lemma Represents.bound (g : h.Represents H) (p q : Input) :
    dist (H p) (H q) ≤ 3/200 * (2*dist p.1 q.1 + dist p.2 q.2) := by
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro z
  rw [Real.dist_eq,g,g,←mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (h.electric_lip _ _ _) (exp_pos (τ z)).le).trans
  rw [←mul_assoc,mul_left_comm (exp (τ z)),
    ←exp_add,show τ z + -(2*τ z) = -τ z by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left (phaseLift_bound p q z) (by norm_num)

def twice : Line →L[ℝ] Line := (2:ℝ) • A

lemma twice_dist (f g : Line) : dist (twice f) (twice g) ≤ 2*dist f g := by
  change dist ((2:ℝ) • A f) ((2:ℝ) • A g) ≤ _
  have he : ‖(2:ℝ) • A f - (2:ℝ) • A g‖ = 2 * dist (A f) (A g) := by
    rw [←smul_sub (2:ℝ) (A f) (A g),norm_smul,←dist_eq_norm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply le_trans (le_of_eq ((dist_eq_norm _ _).trans he))
  exact mul_le_mul_of_nonneg_left (A_dist _ _) (by norm_num)

def recover (H : Input → Line) (p : Input) := twice (twice (H p))

lemma Represents.contract (g : h.Represents H) (p : ℝ × ℝ) :
    LipschitzWith (1/2) (fun u => recover H (p,u)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  apply (twice_dist _ _).trans
  have ha := g.bound (p,u) (p,v)
  simp only [dist_self,mul_zero,zero_add] at ha
  push_cast
  linarith [twice_dist (H (p,u)) (H (p,v)),show 0 ≤ dist u v from dist_nonneg]

end Data
end Gases.RingGas.Scattering

