module

public import Gases.New.RingCoupling

@[expose] public section
/-! Dobrushin stability, with exponent one independent of the two sample sizes. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology Finset
variable {n m : ℕ} [NeZero n] [NeZero m] {κ : ℝ}

abbrev L₁ (n m : ℕ) := PiLp 1 (fun _ : Bool × Edge n m => ℝ)

def pack (P : Plan n m) (x v : Edge n m → ℝ) : L₁ n m :=
  WithLp.toLp 1 (fun z => P.w z.2 * (if z.1 then x z.2 else v z.2))

omit [NeZero n] [NeZero m] in
lemma pack_norm (P : Plan n m) (x v : Edge n m → ℝ) :
    ‖pack P x v‖ = P.avg (fun e => |x e|) + P.avg (fun e => |v e|) := by
  rw [PiLp.norm_eq_of_L1,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [pack,PiLp.toLp_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (P.pos _),
    Bool.false_eq_true,if_false,if_true,Plan.avg]

omit [NeZero n] [NeZero m] in
lemma pack_deriv (P : Plan n m) {x v : ℝ → Edge n m → ℝ} {a : Edge n m → ℝ} {s : ℝ}
    (hx : ∀ i, HasDerivAt (fun t => x t i) (v s i) s)
    (hv : ∀ i, HasDerivAt (fun t => v t i) (a i) s) :
    HasDerivAt (fun t => pack P (x t) (v t)) (pack P (v s) a) s := by
  let L := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Bool × Edge n m => ℝ)).symm
  have H : HasDerivAt (fun t z => P.w z.2 * (if z.1 then x t z.2 else v t z.2))
      (fun z : Bool × Edge n m => P.w z.2 * (if z.1 then v s z.2 else a z.2)) s := by
    refine hasDerivAt_pi.mpr ?_
    rintro ⟨b,i⟩
    cases b
    · exact (hv i).const_mul _
    · exact (hx i).const_mul _
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s H

theorem stability_plan (hk : Small κ) (P : Plan n m) (p : State n) (q : State m)
    {t : ℝ} (ht : 0 ≤ t) :
    P.cost (cover (flow hk t p)) (cover (flow hk t q)) ≤
      P.cost (cover p) (cover q) * exp t := by
  choose r hr dr using fun e : Edge n m => optimal_difference (wrap p.1 e.1) (wrap q.1 e.2)
  let x (s : ℝ) (e : Edge n m) :=
    (flow hk s p).1 e.1 - (flow hk s q).1 e.2 + (r e - (p.1 e.1 - q.1 e.2))
  let v (s : ℝ) (e : Edge n m) := (flow hk s p).2 e.1 - (flow hk s q).2 e.2
  let a (s : ℝ) (e : Edge n m) :=
    acc κ (flow hk s p).1 e.1 - acc κ (flow hk s q).1 e.2
  have agree (s) : Matches (flow hk s p).1 (flow hk s q).1 (x s) := by
    intro e
    unfold x
    rw [AddCircle.coe_add,AddCircle.coe_sub,AddCircle.coe_sub,AddCircle.coe_sub,hr e]
    simp only [wrap,sub_self,add_zero]
  let g := fun s => pack P (x s) (v s)
  let g' := fun s => pack P (v s) (a s)
  have D (s) : HasDerivAt g (g' s) s :=
    pack_deriv P (fun e => (((trajectory hk p).x s e.1).sub
      ((trajectory hk q).x s e.2)).add_const _) (fun e => ((trajectory hk p).v s e.1).sub
        ((trajectory hk q).v s e.2))
  have b (s) : ‖g' s‖ ≤ 1*‖g s‖ + 0 := by
    rw [one_mul,add_zero]
    unfold g g'
    rw [pack_norm,pack_norm,add_comm]
    exact add_le_add_left (force_delta hk (agree s) P) _
  have init : ‖g 0‖ = P.cost (cover p) (cover q) := by
    rw [show g 0 = pack P (x 0) (v 0) from rfl,pack_norm,Plan.cost,P.map_add]
    simp only [x,v,flow_zero,add_sub_cancel,dr,cover]
  have C : Continuous g := continuous_iff_continuousAt.mpr fun s => (D s).continuousAt
  have G := norm_le_gronwallBound_of_norm_deriv_right_le C.continuousOn
    (fun s _ => (D s).hasDerivWithinAt) init.le (fun s _ => b s) t ⟨ht,le_rfl⟩
  rw [gronwallBound_ε0,sub_zero,one_mul] at G
  apply le_trans _ G
  unfold g
  rw [pack_norm,Plan.cost,P.map_add]
  apply add_le_add_left
  apply P.mono
  intro e
  rw [dist_eq_norm]
  exact ((congrArg norm (agree t e)).symm.le.trans (short _))

theorem empirical_stability (hk : Small κ) (p : Gas n) (q : Gas m) {t : ℝ} (ht : 0 ≤ t) :
    W₁ (physical hk t p) (physical hk t q) ≤ W₁ p q * exp t := by
  obtain ⟨x,rfl⟩ := cover_onto p
  obtain ⟨y,rfl⟩ := cover_onto q
  rw [physical_cover,physical_cover,← div_le_iff₀ (exp_pos _)]
  refine le_ciInf fun P => (div_le_iff₀ (exp_pos _)).mpr ?_
  exact (W₁_le P _ _).trans (stability_plan hk P x y ht)

end Gases.RingGas
