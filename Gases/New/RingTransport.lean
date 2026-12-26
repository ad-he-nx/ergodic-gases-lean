module

public import Gases.New.RingTorus
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section
/-! Finite couplings for empirical distributions, including different
particle numbers. The cost uses circular distance plus absolute speed
difference. Particle labels can be split between arbitrarily many partners. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology Finset
variable {n m : ℕ} [NeZero n] [NeZero m] {κ : ℝ}


abbrev Edge (n m : ℕ) := Fin n × Fin m

structure Plan (n m : ℕ) where
  w : Edge n m → ℝ
  pos : ∀ i, 0 ≤ w i
  row : ∀ i, (∑ j, w (i,j)) = (n:ℝ)⁻¹
  col : ∀ j, (∑ i, w (i,j)) = (m:ℝ)⁻¹

instance : Nonempty (Plan n m) := by
  refine ⟨⟨fun _ => (n:ℝ)⁻¹ * (m:ℝ)⁻¹, fun _ => by positivity,?_,?_⟩⟩
  · intro i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  · intro i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp

def Plan.avg (P : Plan n m) (g : Edge n m → ℝ) := ∑ e, P.w e * g e

omit [NeZero n] [NeZero m] in
lemma Plan.left (P : Plan n m) (g : Fin n → ℝ) :
    P.avg (fun e => g e.1) = (n:ℝ)⁻¹ * ∑ i, g i := by
  rw [avg,Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by dsimp only; rw [←sum_mul,P.row]

omit [NeZero n] [NeZero m] in
lemma Plan.right (P : Plan n m) (g : Fin m → ℝ) :
    P.avg (fun e => g e.2) = (m:ℝ)⁻¹ * ∑ i, g i := by
  rw [avg,Fintype.sum_prod_type,sum_comm,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by dsimp only; rw [←sum_mul,P.col]

omit [NeZero n] [NeZero m] in
lemma Plan.map_add (P : Plan n m) (f g : Edge n m → ℝ) :
    P.avg (fun e => f e + g e) = P.avg f + P.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

omit [NeZero n] [NeZero m] in
lemma Plan.mono (P : Plan n m) {f g : Edge n m → ℝ} (h : ∀ e, f e ≤ g e) :
    P.avg f ≤ P.avg g := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (P.pos e)

omit [NeZero m] in
lemma Plan.const (P : Plan n m) (b : ℝ) : P.avg (fun _ => b) = b := by
  rw [P.left (fun _ => b),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀]
  exact_mod_cast NeZero.ne n

def Plan.cost (P : Plan n m) (p : Gas n) (q : Gas m) :=
  P.avg fun e => dist (p.1 e.1) (q.1 e.2) + |p.2 e.1-q.2 e.2|

/-- Primal Wasserstein distance for the two empirical laws. -/
def W₁ (p : Gas n) (q : Gas m) := ⨅ P : Plan n m, P.cost p q

omit [NeZero n] [NeZero m] in
lemma Plan.cost_nonneg (P : Plan n m) (p : Gas n) (q : Gas m) : 0 ≤ P.cost p q :=
  sum_nonneg fun e _ => mul_nonneg (P.pos e) (add_nonneg dist_nonneg (abs_nonneg _))

omit [NeZero n] [NeZero m] in
lemma W₁_le (P : Plan n m) (p : Gas n) (q : Gas m) : W₁ p q ≤ P.cost p q :=
  ciInf_le ⟨0,forall_mem_range.mpr fun R => R.cost_nonneg p q⟩ P

lemma W₁_nonneg (p : Gas n) (q : Gas m) : 0 ≤ W₁ p q :=
  le_ciInf fun P => P.cost_nonneg p q

lemma optimal_difference (x y : Angle) :
    ∃ r : ℝ, (r : Angle) = x-y ∧ |r| = dist x y := by
  let r := AddCircle.measurableEquivIco (2*π) (-π) (x-y)
  have e : (r.val : Angle) = x-y :=
    (AddCircle.measurableEquivIco (2*π) (-π)).symm_apply_apply _
  refine ⟨r.val,e,?_⟩
  rw [dist_eq_norm,←e]
  apply Eq.symm
  apply (AddCircle.norm_coe_eq_abs_iff _ (by positivity)).mpr
  rw [abs_of_pos (show (0:ℝ)<2*π by positivity),abs_le]
  constructor <;> linarith [r.property.1,r.property.2]

lemma short (x : ℝ) : ‖(x : Angle)‖ ≤ |x| := by
  rw [←Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

end Gases.RingGas
