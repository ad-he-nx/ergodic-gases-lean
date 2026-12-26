module

public import Gases.New.RingTransport
public import Gases.New.RingQuantified

@[expose] public section
/-! Probability estimates for empirical Wasserstein balls.
The cover by angle boxes does not require the optimal assignment theorem. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
variable {n m : ℕ} [NeZero n] [NeZero m] {κ : ℝ}

open scoped ENNReal
variable {a : ℝ}

lemma W₁_lt {p : Gas n} {q : Gas m} :
    W₁ p q < a ↔ ∃ P : Plan n m, P.cost p q < a := by
  refine ⟨?_,fun ⟨P,hP⟩ => (W₁_le P p q).trans_lt hP⟩
  intro h
  by_contra! H
  exact h.not_ge (le_ciInf H)

lemma open_W₁ (p : Gas n) (a : ℝ) :
    IsOpen {q : Gas m | W₁ q p < a} := by
  have E : {q : Gas m | W₁ q p < a} = ⋃ P : Plan m n, {q | P.cost q p < a} :=
    by ext q; simp only [mem_setOf_eq,mem_iUnion,W₁_lt]
  rw [E]
  refine isOpen_iUnion fun P => isOpen_lt ?_ continuous_const
  unfold Plan.cost Plan.avg
  fun_prop

def sameLabel (n : ℕ) : Plan n n where
  w e := if e.1 = e.2 then (n:ℝ)⁻¹ else 0
  pos _ := by split <;> positivity
  row _ := by simp
  col _ := by simp

lemma same_bound (p q : State n) :
    W₁ (cover q) (cover p) ≤ 2*‖q-p‖ := by
  let P := sameLabel n
  apply (W₁_le P _ _).trans
  rw [Plan.cost,←P.const (2*‖q-p‖)]
  apply Finset.sum_le_sum
  rintro ⟨i,j⟩ _
  by_cases e : i = j
  · subst j
    apply mul_le_mul_of_nonneg_left _ (P.pos _)
    change dist (wrap q.1 i) (wrap p.1 i) + |q.2 i - p.2 i| ≤ _
    rw [dist_eq_norm,wrap,wrap,←AddCircle.coe_sub,two_mul ‖q-p‖]
    exact add_le_add ((short _).trans ((abs_coord (q.1-p.1) i).trans (norm_fst_le (q-p))))
      ((abs_coord (q.2-p.2) i).trans (norm_snd_le (q-p)))
  · simp [P,sameLabel,e]

lemma near_label {p q : Gas n} (h : W₁ q p < a / n) (i : Fin n) :
    ∃ j, dist (q.1 i) (p.1 j) < a := by
  obtain ⟨P,hP⟩ := W₁_lt.mp h
  by_contra! H
  apply hP.not_ge
  have A : (n:ℝ)⁻¹*a ≤ ∑ j, P.w (i,j) *
      (dist (q.1 i) (p.1 j) + |q.2 i - p.2 j|) := by
    rw [←P.row i,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((H j).trans (le_add_of_nonneg_right (abs_nonneg _))) (P.pos _)
  rw [Plan.cost,Plan.avg,Fintype.sum_prod_type,div_eq_inv_mul]
  exact A.trans (Finset.single_le_sum (f:=fun i => ∑ j, P.w (i,j) *
    (dist (q.1 i) (p.1 j) + |q.2 i - p.2 j|)) (fun k _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (P.pos _) (add_nonneg dist_nonneg (abs_nonneg _))) (Finset.mem_univ i))

lemma near_boxes (p : State n) (a : ℝ) :
    {q : Gas n | W₁ q (cover p) < a/n} ⊆
      ⋃ f : Fin n → Fin n, Prod.fst ⁻¹' arcs (p.1 ∘ f) a := by
  intro q hq
  choose f hf using near_label (p:=cover p) (q:=q) hq
  refine mem_iUnion.mpr ⟨f,?_⟩
  intro i _
  obtain ⟨r,hr,hd⟩ := optimal_difference (q.1 i) ((cover p).1 (f i))
  refine ⟨r+p.1 (f i),?_,?_⟩
  · rw [mem_ball,Real.dist_eq,Function.comp_apply,add_sub_cancel_right,hd]
    exact hf i
  · dsimp only
    rw [AddCircle.coe_add,hr]
    exact sub_add_cancel _ _


lemma W₁_upper (hn : 3 ≤ n) (hk : Small κ) (p : State n) (ha : 0 < a) (ha' : a ≤ 1) :
    shellLaw κ n {q | W₁ q (cover p) < a/n/n} ≤ ENNReal.ofReal ((2*a)^n) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (n:ℝ) ≠ 0 := by linarith
  have h (f : Fin n → Fin n) : shellLaw κ n (Prod.fst ⁻¹' arcs (p.1 ∘ f) (a/n)) ≤
      ENNReal.ofReal ((2*(a/n))^n) := by
    rw [← Measure.map_apply measurable_fst (arcs_meas _ _),shell_marginal]
    exact (arcs_bounds hn hk _ (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; linarith)).2
  apply (measure_mono (near_boxes p (a/n))).trans
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum h).trans
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
  have e : (↑(n^n):ℝ≥0∞) = ENNReal.ofReal ((n:ℝ)^n) := by simp
  rw [e,← ENNReal.ofReal_mul (by positivity),←mul_pow,
    show (n:ℝ) * (2*(a/n)) = 2*a by field_simp]

lemma W₁_lower (hn : 3 ≤ n) (hk : Small κ) {p : State n} (hp : p ∈ shell κ n)
    (ha : 0 < a) (ha' : a ≤ 1) :
    ENNReal.ofReal (((a/(256*n))^(2*n))^3) ≤
      shellLaw κ n {q | W₁ q (cover p) < a/n/n} := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let r := a/n/n/2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    have H := div_le_self ha.le hn'
    have G := div_le_self (div_nonneg ha.le (Nat.cast_nonneg n)) hn'
    unfold r
    linarith
  apply le_trans _ ((shell_lower hn hk hp hr hr').trans (measure_mono (t := {q | W₁ q (cover p) < a/n/n}) ?_))
  · apply ENNReal.ofReal_le_ofReal
    rw [←pow_mul,Nat.mul_comm (2*n) 3,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    unfold r
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le ha' (n:=2)) ha.le]
  · rintro _ ⟨q,hq,rfl⟩
    rw [mem_ball,dist_eq_norm] at hq
    apply (same_bound p q).trans_lt
    unfold r at hq
    linarith

end Gases.RingGas
