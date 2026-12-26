module

public import Gases.New.RingTransport

@[expose] public section
/-! Pairwise force comparison in the coupling, with individually chosen
lifts of angle differences. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology Finset
variable {n m : ℕ} [NeZero n] [NeZero m] {κ : ℝ}

variable {x : Vec n} {y : Vec m} {r : Edge n m → ℝ}
def Matches (x : Vec n) (y : Vec m) (r : Edge n m → ℝ) :=
  ∀ e, (r e : Angle) = wrap x e.1 - wrap y e.2

omit [NeZero n] [NeZero m] in
lemma pair_delta (h : Matches x y r) (e d : Edge n m) (κ : ℝ) :
    |K κ (x e.1 - x d.1) - K κ (y e.2 - y d.2)| ≤
      5 * |κ| * (|r e| + |r d|) := by
  let z := r e - r d + (y e.2-y d.2)
  have he : ((x e.1 - x d.1 : ℝ) : Angle) = z := by
    unfold z
    rw [AddCircle.coe_add,AddCircle.coe_sub,AddCircle.coe_sub,AddCircle.coe_sub,h e,h d]
    change wrap x e.1 - wrap x d.1 = _ + (wrap y e.2 - wrap y d.2)
    abel
  rw [K_eq_of_wrap he]
  apply (force_lip _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show z - (y e.2-y d.2) = r e - r d by unfold z; abel]
  exact abs_sub _ _

omit [NeZero m] in
lemma mean_delta (h : Matches x y r) (P : Plan n m) (e : Edge n m) (κ : ℝ) :
    |acc κ x e.1 - acc κ y e.2| ≤
      5 * |κ| * (|r e| + P.avg (fun d => |r d|)) := by
  rw [acc,acc,← P.left,← P.right,Plan.avg,Plan.avg,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have E : P.avg (fun d => 5 * |κ| * (|r e| + |r d|)) =
      5 * |κ| * (|r e| + P.avg (fun d => |r d|)) := by
    rw [show |r e| + P.avg (fun d => |r d|) = P.avg (fun d => |r e| + |r d|) by
      rw [P.map_add,P.const],Plan.avg,Plan.avg,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [←E]
  apply Finset.sum_le_sum
  intro d hd
  rw [←mul_sub,abs_mul,abs_of_nonneg (P.pos d)]
  exact mul_le_mul_of_nonneg_left (pair_delta h e d κ) (P.pos d)

omit [NeZero m] in
lemma force_delta (hk : Small κ) (h : Matches x y r) (P : Plan n m) :
    P.avg (fun e => |acc κ x e.1 - acc κ y e.2|) ≤ P.avg (fun d => |r d|) := by
  let B := P.avg (fun d => |r d|)
  have bp : 0 ≤ B := sum_nonneg fun d _ => mul_nonneg (P.pos d) (abs_nonneg _)
  apply (P.mono (fun e => mean_delta h P e κ)).trans
  have E : P.avg (fun e => 5 * |κ| * (|r e| + B)) =
      5 * |κ| * P.avg (fun e => |r e| + B) := by
    rw [Plan.avg,Plan.avg,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  change P.avg (fun e => 5 * |κ| * (|r e| + B)) ≤ B
  rw [E,P.map_add,P.const]
  change 5 * |κ| * (B + B) ≤ B
  nlinarith [mul_le_mul_of_nonneg_right hk.abs_le bp]

end Gases.RingGas
