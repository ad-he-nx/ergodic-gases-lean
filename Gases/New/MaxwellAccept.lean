module

public import Gases.New.MaxwellLaw

@[expose] public section
/-! A factorial lower bound for prescribed occupations. If each site sees
at most C times the average total normalized density, symmetrizing over
labels gives a cost at most exponential in the particle number. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {n : ℕ}

def accepted {α : Type*} (C : Fin n → Set α) :=
  {z : Fin n → α | ∃ σ : Equiv.Perm (Fin n), ∀ i, z i ∈ C (σ i)}

lemma accepted_meas {α : Type*} [MeasurableSpace α] {C : Fin n → Set α}
    (hm : ∀ i, MeasurableSet (C i)) : MeasurableSet (accepted C) := by
  have he : accepted C = ⋃ σ : Equiv.Perm (Fin n), Set.univ.pi (fun i => C (σ i)) := by
    ext z; simp [accepted,Set.mem_pi]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.univ_pi fun _ => hm _

private lemma sym_bound (A : Fin n → Fin n → ℝ) (hp : ∀ i j, 0 ≤ A i j) {B : ℝ}
    (hb : ∀ i, ∑ j, A i j ≤ B) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) ≤ B^n := by
  have h : (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) ≤
      ∑ f : Fin n → Fin n, ∏ i, A i (f i) :=
    by
      let g : Equiv.Perm (Fin n) ↪ (Fin n → Fin n) :=
        ⟨fun σ => σ,fun _ _ h => Equiv.ext (congrFun h)⟩
      have hh := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun z : Fin n → Fin n => ∏ i, A i (z i))
        (Finset.subset_univ (Finset.univ.map g))
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => hp _ _))
      rw [Finset.sum_map] at hh
      exact hh
  rw [← Fintype.prod_sum A] at h
  exact h.trans ((Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => hp i _)
    (fun i _ => hb i)).trans_eq (by simp))

variable {C : Fin n → Set Particle} {p : Fin n → ℝ}
def scoreCell (C : Fin n → Set Particle) (p : Fin n → ℝ) (i : Fin n) :=
  (C i).indicator (fun _ => (p i)⁻¹)

lemma score_pos (hp : ∀ i, 0 < p i) (x : Particle) (i : Fin n) :
    0 ≤ scoreCell C p i x :=
  indicator_nonneg (fun _ _ => (inv_pos.mpr (hp i)).le) _

lemma accepted_lower [NeZero n] (hm : ∀ i, MeasurableSet (C i)) (hp : ∀ i, 0 < p i)
    (hμ : ∀ i, p i ≤ equilibrium.real (C i))
    (hB : ∀ x : Particle, ∑ i, scoreCell C p i x ≤ 4*n) :
    ENNReal.ofReal (exp (-4*n)) ≤
      Measure.pi (fun _ : Fin n => equilibrium) (accepted C) := by
  let μ := Measure.pi (fun _ : Fin n => equilibrium)
  let A (σ : Equiv.Perm (Fin n)) (x : Fin n → Particle) :=
    ∏ i, scoreCell C p (σ i) (x i)
  have he (σ : Equiv.Perm (Fin n)) : Integrable (A σ) μ :=
    Integrable.fintype_prod (f := fun i => scoreCell C p (σ i))
      (fun i => (integrable_const _).indicator (hm _))
  have hl (σ : Equiv.Perm (Fin n)) : 1 ≤ ∫ x, A σ x ∂μ := by
    unfold A μ
    rw [integral_fintype_prod_eq_prod (fun i => scoreCell C p (σ i))]
    rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin n))) (M := ℝ)]
    apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
    intro i _
    rw [scoreCell,integral_indicator_const _ (hm _),smul_eq_mul,← div_eq_mul_inv]
    exact (one_le_div (hp _)).mpr (hμ _)
  let B := ((4:ℝ)*n)^n
  have hu (x : Fin n → Particle) :
      ∑ σ, A σ x ≤ (accepted C).indicator (fun _ => B) x := by
    by_cases h : x ∈ accepted C
    · rw [indicator_of_mem h]
      exact sym_bound (fun i j => scoreCell C p j (x i)) (fun _ _ => score_pos hp _ _)
        (fun i => hB (x i))
    rw [indicator_of_notMem h]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro σ _
    have hn : ¬∀ i, x i ∈ C (σ i) := fun hh => h ⟨σ,hh⟩
    obtain ⟨i,hi⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  have H := integral_mono (integrable_finsetSum _ (fun σ _ => he σ))
    ((integrable_const _).indicator (accepted_meas hm)) hu
  rw [integral_finsetSum _ (fun σ _ => he σ),integral_indicator_const _ (accepted_meas hm),
    smul_eq_mul] at H
  have hb : (n.factorial:ℝ) ≤ μ.real (accepted C) * B := by
    apply le_trans _ H
    simpa [Fintype.card_perm] using! (Finset.sum_le_sum
      (s := Finset.univ) (fun σ _ => hl σ))
  have hn := size_pos n
  have hv : exp (-4*n) * B ≤ (n.factorial:ℝ) := by
    have hc : B ≤ exp (3*n)*(n:ℝ)^n := by
      unfold B
      rw [mul_pow,mul_comm (3:ℝ),exp_nat_mul]
      gcongr; linarith [Real.add_one_le_exp 3]
    apply (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans
    rw [← mul_assoc,←exp_add,show -4*(n:ℝ)+3*n= -n by ring,exp_neg,inv_mul_eq_div,
      div_le_iff₀ (exp_pos _)]
    have h := (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp
      (Real.pow_div_factorial_le_exp n hn.le n)
    rwa [mul_comm (n.factorial:ℝ)]
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
  exact le_of_mul_le_mul_right (hv.trans hb) (by unfold B; positivity)

end Gases.RingGas.Maxwell
