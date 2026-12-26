module

public import Gases.New.RingPrepared
public import Gases.New.RingSymmetry
public import Gases.New.RingOrbitBound

@[expose] public section
/-! Initial conditions that accommodate permutations and a small common rotation.
The rotation can be chosen to realize any prescribed total angle. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
variable [NeZero n] {a T ε : ℝ}

lemma W₁_shift (p q : Gas n) (b : Angle) :
    W₁ p q ≤ W₁ (rotateGas b p) q + ‖b‖ := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun P => sub_le_iff_le_add.mpr ((W₁_le P p q).trans ?_)
  rw [Plan.cost,Plan.cost,← P.const ‖b‖,← P.map_add]
  apply P.mono
  intro e
  have H := dist_triangle (p.1 e.1) (b + p.1 e.1) (q.1 e.2)
  rw [show dist (p.1 e.1) (b + p.1 e.1) = ‖b‖ by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_right]] at H
  change dist (p.1 e.1) (q.1 e.2) + |p.2 e.1-q.2 e.2| ≤
    dist (b+p.1 e.1) (q.1 e.2) + |p.2 e.1-q.2 e.2| + ‖b‖
  linarith

omit [NeZero n] in
lemma root_short (b : Angle) : ‖angleRoot n b‖ ≤ π/n := by
  let z := AddCircle.measurableEquivIco (2*π) (-π) b
  apply (short (z.val/(n:ℝ))).trans
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith [z.property.1,z.property.2]

def orbitPatch (x : State n) (a : ℝ) :=
  {p : Gas n | ∃ b : Angle, ‖b‖ ≤ π/n ∧ ∃ σ : Equiv.Perm (Fin n),
    relabel σ (rotateGas b p) ∈ cover '' ball x a}

omit [NeZero n] in
lemma orbitPatch_open (x : State n) (a : ℝ) : IsOpen (orbitPatch x a) := by
  rw [orbitPatch, setOf_exists]
  apply isOpen_iUnion
  intro b
  by_cases h : ‖b‖ ≤ π/n
  · simp only [h,true_and,setOf_exists]
    apply isOpen_iUnion
    intro σ
    have hc : Continuous (fun p : Gas n => relabel σ (rotateGas b p)) := by
      unfold relabel rotateGas
      apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
        simp only [Function.comp_apply,Pi.add_apply] <;> fun_prop
    exact (cover_open _ isOpen_ball).preimage hc
  · simp [h]

omit [NeZero n] in
lemma orbitPatch_permutation (σ : Equiv.Perm (Fin n)) (p : Gas n) (x : State n) (a : ℝ) :
    relabel σ p ∈ orbitPatch x a ↔ p ∈ orbitPatch x a := by
  constructor
  · rintro ⟨b,hb,τ,hτ⟩
    exact ⟨b,hb,τ.trans σ,hτ⟩
  · rintro ⟨b,hb,τ,hτ⟩
    refine ⟨b,hb,τ.trans σ.symm,?_⟩
    rw [show relabel (τ.trans σ.symm) (rotateGas b (relabel σ p)) =
        relabel τ (rotateGas b p) by
      ext i <;> simp [relabel,rotateGas,spin]]
    exact hτ

omit [NeZero n] in
lemma orbitPatch_contains {p : Gas n} {x : State n} (hp : p ∈ cover '' ball x a) :
    p ∈ orbitPatch x a ∧ ∀ γ, tune γ p ∈ orbitPatch x a := by
  have h : rotateGas 0 p = p := by simp [rotateGas,show spin n 0 = 0 by rfl]
  refine ⟨⟨0,by rw [norm_zero]; positivity,Equiv.refl _,?_⟩,fun γ => ?_⟩
  · rw [h]; exact hp
  · refine ⟨-angleRoot n (γ-J p),by rw [norm_neg]; exact root_short _,Equiv.refl _,?_⟩
    rw [tune,rotate_add,neg_add_cancel,h]
    exact hp

omit [NeZero n] in
lemma thin_bound (hn : 4096 ≤ n) (ha : 0 < a) : 2*(a/n/n/n/n) ≤ a/2 := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  have hc : a/n ≤ a/4 := div_le_div_of_nonneg_left ha.le (by norm_num) hn'
  have H (b : ℝ) (hb : 0 ≤ b) : b/n ≤ b := div_le_self hb (by linarith)
  linarith [H (a/n/n/n) (by positivity), H (a/n/n) (by positivity), H (a/n) (by positivity)]

lemma orbitPatch_near (hn : 4096 ≤ n) (ha : 0 < a) {p : Gas n} {x : State n}
    (hp : p ∈ orbitPatch x (a/n/n/n/n)) :
    ∃ b : Angle, ‖b‖ ≤ π/n ∧ W₁ (rotateGas b p) (cover x) ≤ a/2 := by
  obtain ⟨b,hb,σ,q,hq,eq⟩ := hp
  refine ⟨b,hb,?_⟩
  rw [← W₁_relabel σ,←eq]
  rw [mem_ball,dist_eq_norm] at hq
  exact (same_bound _ _).trans (by linarith [thin_bound hn ha])

omit [NeZero n] in
lemma orbitPatch_sub (x : State n) (a : ℝ) : orbitPatch x a ⊆ permBox x a := by
  rintro p ⟨b,hb,σ,hσ⟩
  refine mem_iUnion.mpr ⟨σ.symm,b,?_⟩
  have e := (relabel_ball σ.symm (relabel σ (rotateGas b p)) x a).mpr hσ
  rwa [show relabel σ.symm (relabel σ (rotateGas b p)) = rotateGas b p by
    ext i <;> simp [relabel]] at e

end Gases.RingGas
