module

public import Gases.Models

public import Gases.New.RingTests

@[expose] public section
/-! Label invariance and stability of force-mode measurements. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
variable {n m : ℕ} [NeZero n] [NeZero m] {κ : ℝ}

def Plan.relabelLeft (P : Plan n m) (σ : Equiv.Perm (Fin n)) : Plan n m where
  w e := P.w (σ e.1,e.2)
  pos _ := P.pos _
  row i := P.row (σ i)
  col j := (Equiv.sum_comp σ (fun i => P.w (i,j))).trans (P.col j)

omit [NeZero n] [NeZero m] in
lemma relabel_cost (P : Plan n m) (σ : Equiv.Perm (Fin n)) (p : Gas n) (q : Gas m) :
    (P.relabelLeft σ).cost (relabel σ p) q = P.cost p q := by
  simp only [Plan.cost,Plan.avg,Fintype.sum_prod_type,Plan.relabelLeft,relabel,Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => ∑ j, P.w (i,j) *
    (dist (p.1 i) (q.1 j) + |p.2 i - q.2 j|))

lemma W₁_relabel (σ : Equiv.Perm (Fin n)) (p : Gas n) (q : Gas m) :
    W₁ (relabel σ p) q = W₁ p q := by
  have H (s : Equiv.Perm (Fin n)) (x : Gas n) : W₁ (relabel s x) q ≤ W₁ x q := by
    refine le_ciInf fun P => (W₁_le (P.relabelLeft s) _ _).trans_eq ?_
    exact relabel_cost .. 
  refine le_antisymm (H σ p) ?_
  have h : relabel σ.symm (relabel σ p) = p := by ext <;> simp [relabel]
  simpa only [h] using! H σ.symm (relabel σ p)

lemma perturb_modes (hk : Small κ) (p : Gas n) (q : Gas m) {T t : ℝ} (ht : t ∈ Icc 0 T)
    (h : W₁ q p ≤ exp (-2*T)) (θ : ℝ) :
    |observable (physical hk t q) 1 θ| + |observable (physical hk t q) 2 θ| ≤
      |observable (physical hk t p) 1 θ| + |observable (physical hk t p) 2 θ| + 3*exp (-t) := by
  have H : W₁ (physical hk t q) (physical hk t p) ≤ exp (-t) := by
    apply (empirical_stability hk q p ht.1).trans
    apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [ht.2])
  have le (k : ℕ) (hK : 0 < k) : |observable (physical hk t q) k θ| ≤
      |observable (physical hk t p) k θ| + k*exp (-t) := by
    have d := (abs_abs_sub_abs_le_abs_sub _ _).trans
      ((mode_W₁ (physical hk t q) (physical hk t p) hK θ).trans
        (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg k)))
    linarith [(le_abs_self _).trans d]
  have A := le 1 (by decide)
  have B := le 2 (by decide)
  norm_num at A B
  linarith

end Gases.RingGas
