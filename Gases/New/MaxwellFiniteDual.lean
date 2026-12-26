module

public import Gases.New.MaxwellSeparation

@[expose] public section
/-! Finite Kantorovich duality in the circular-plus-velocity metric. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {n m : ℕ} [NeZero n] [NeZero m] {l d b : ℝ} {p : Gas n} {q : Gas m}

def infimal (q : Gas m) (v : Vec m) (l : ℝ) (x : Particle) :=
  ⨅ j, v j + l*cost x (label q j)

omit [NeZero m] in
lemma infimal_le (q : Gas m) (v : Vec m) (l : ℝ) (x : Particle) (j : Fin m) :
    infimal q v l x ≤ v j + l*cost x (label q j) :=
  ciInf_le (finite_range _).bddBelow j

lemma infimal_diff (q : Gas m) (v : Vec m) (hl : 0 < l) (x y : Particle) :
    infimal q v l x - infimal q v l y ≤ l * cost x y := by
  rw [sub_le_comm]
  apply le_ciInf
  intro j
  linarith [infimal_le q v l x j,mul_le_mul_of_nonneg_left (cost_tri x y (label q j)) hl.le]

def envelopeTest (q : Gas m) (v : Vec m) (hl : 0 < l) : Probe where
  eval x := (infimal q v l x - infimal q v l (0,0))/l
  anchor := by simp
  lip x y := by
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hl,div_le_iff₀ hl,
      mul_comm _ l,abs_le]
    constructor
    · have h := infimal_diff q v hl y x
      rw [cost_comm] at h
      linarith
    · exact infimal_diff q v hl x y

omit [NeZero n] in
lemma envelope_bound (u : Vec n) (v : Vec m) (hl : 0 < l)
    (hu : ∀ i j, b < u i+v j+l*parcel p q (i,j)) (i : Fin n) (j : Fin m) :
    b ≤ u i+v j+l*((envelopeTest q v hl).eval (label p i) -
      (envelopeTest q v hl).eval (label q j)) := by
  have he : b-u i ≤ infimal q v l (label p i) := by
    apply le_ciInf
    intro k
    unfold parcel at hu
    linarith [hu i k]
  have hv : infimal q v l (label q j) ≤ v j := by
    simpa [cost] using! infimal_le q v l (label q j) j
  simp only [envelopeTest,← sub_div,mul_div_cancel₀ _ hl.ne']
  linarith

lemma average_bound (u : Vec n) (v : Vec m) (F : Probe)
    (hu : ∀ i j, b ≤ u i+v j+l*(F.eval (label p i)-F.eval (label q j))) :
    b ≤ (n:ℝ)⁻¹*(∑ i,u i)+(m:ℝ)⁻¹*(∑ j,v j)+l*(test p F-test q F) := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Plan n m))
  have h := P.mono (f := fun _ => b) (g := fun e => u e.1 + v e.2 +
    l*(F.eval (label p e.1)-F.eval (label q e.2))) (fun e => hu _ _)
  have he (f g : Edge n m → ℝ) :
      P.avg (fun e => l*(f e-g e)) = l*(P.avg f-P.avg g) := by
    simp only [Plan.avg,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,mul_left_comm]
  rw [P.const,P.map_add,P.map_add,P.left u,P.right v,
    he (fun i => F.eval (label p i.1)) (fun j => F.eval (label q j.2)),
    P.left (fun i => F.eval (label p i)),P.right (fun j => F.eval (label q j))] at h
  exact h

theorem finite_transport (h : ∀ F, test p F - test q F ≤ d) :
    ∃ P : Plan n m, P.cost p q ≤ d := by
  by_contra! hP
  obtain ⟨u,v,l,b,hl,hb,hu⟩ := separate p q hP
  have he := average_bound u v (envelopeTest q v hl) (envelope_bound u v hl hu)
  exact (not_lt.mpr he) (lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h _) hl.le)) hb)

end Gases.RingGas.Maxwell
