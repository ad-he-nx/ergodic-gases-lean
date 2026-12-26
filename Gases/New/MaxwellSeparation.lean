module

public import Gases.New.MaxwellFree
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
/-! A finite-dimensional transport alternative. The simplex of edge
masses maps to a compact convex set of marginals and costs. Separating a
point below the optimum yields two finite arrays of dual potentials. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {n m : ℕ}

abbrev Margins (n m : ℕ) := Vec n × Vec m × ℝ
def parcel (p : Gas n) (q : Gas m) (e : Edge n m) :=
  cost (label p e.1) (label q e.2)
def proposal (n m : ℕ) (d : ℝ) : Margins n m :=
  (fun _ => (n:ℝ)⁻¹, fun _ => (m:ℝ)⁻¹,d)
def allocation (p : Gas n) (q : Gas m) : (Edge n m → ℝ) →ₗ[ℝ] Margins n m where
  toFun w := (fun i => ∑ j, w (i,j),fun j => ∑ i,w (i,j),∑ e, w e * parcel p q e)
  map_add' u v := by
    ext <;> simp [Finset.sum_add_distrib,add_mul]
  map_smul' a u := by
    ext <;> simp [Finset.mul_sum,mul_assoc]

lemma allocation_apply (p : Gas n) (q : Gas m) (w : Edge n m → ℝ) :
    allocation p q w =
      (fun i => ∑ j, w (i,j),fun j => ∑ i,w (i,j),∑ e, w e * parcel p q e) := rfl
lemma parcel_cost (p : Gas n) (q : Gas m) (P : Plan n m) :
    (∑ e, P.w e * parcel p q e) = P.cost p q := by
  simp only [Plan.cost,Plan.avg,parcel,cost,label,Real.dist_eq]
lemma atom_allocation (p : Gas n) (q : Gas m) (i : Fin n) (j : Fin m) :
    allocation p q (Pi.single (i,j) 1) =
      (Pi.single i 1,Pi.single j 1,parcel p q (i,j)) := by
  rw [allocation_apply]
  ext <;> simp [Pi.single_apply,ite_and]
lemma plan_allocation (p : Gas n) (q : Gas m) (P : Plan n m) :
    allocation p q P.w = proposal n m (P.cost p q) := by
  simp [allocation_apply,P.row,P.col,parcel_cost,proposal]

lemma plan_simplex [NeZero n] (P : Plan n m) : P.w ∈ stdSimplex ℝ (Edge n m) := by
  refine ⟨P.pos,?_⟩
  have H := P.const 1
  simpa only [Plan.avg,mul_one] using! H

lemma plan_of_allocation (p : Gas n) (q : Gas m) {d : ℝ}
    (h : proposal n m d ∈ allocation p q '' stdSimplex ℝ (Edge n m)) :
    ∃ P : Plan n m, P.cost p q = d := by
  obtain ⟨w,hw,he⟩ := h
  simp only [proposal,allocation_apply,Prod.mk.injEq] at he
  let P : Plan n m := ⟨w,hw.1,fun i => congrFun he.1 i, fun j => congrFun he.2.1 j⟩
  exact ⟨P,(parcel_cost _ _ P).symm.trans he.2.2⟩

def rowDual (f : Margins n m →L[ℝ] ℝ) (i : Fin n) := f (Pi.single i 1,0,0)
def colDual (f : Margins n m →L[ℝ] ℝ) (j : Fin m) := f (0,Pi.single j 1,0)
def multiplier (f : Margins n m →L[ℝ] ℝ) := f (0,0,1)

lemma dual_atom (f : Margins n m →L[ℝ] ℝ) (i : Fin n) (j : Fin m) (d : ℝ) :
    f (Pi.single i 1,Pi.single j 1,d) = rowDual f i + colDual f j + multiplier f*d := by
  rw [rowDual,colDual,multiplier,mul_comm _ d,← smul_eq_mul,← map_smul,← map_add,← map_add]
  simp
lemma dual_proposal (f : Margins n m →L[ℝ] ℝ) (d : ℝ) :
    f (proposal n m d) = (n:ℝ)⁻¹ * ∑ i,rowDual f i + (m:ℝ)⁻¹ * ∑ j,colDual f j +
      multiplier f*d := by
  unfold rowDual colDual multiplier
  rw [mul_comm _ d,← smul_eq_mul,← smul_eq_mul,← smul_eq_mul,
    ← map_sum,← map_sum,← map_smul,← map_smul,← map_smul,← map_add,← map_add]
  congr 1
  ext <;> simp [proposal,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

theorem separate [NeZero n] [NeZero m] (p : Gas n) (q : Gas m) {d : ℝ}
    (h : ∀ P : Plan n m, d < P.cost p q) :
    ∃ (u : Vec n) (v : Vec m) (l b : ℝ), 0 < l ∧
      (n:ℝ)⁻¹*(∑ i,u i)+(m:ℝ)⁻¹*(∑ j,v j)+l*d < b ∧
      ∀ i j, b < u i+v j+l*parcel p q (i,j) := by
  have hs : proposal n m d ∉ allocation p q '' stdSimplex ℝ (Edge n m) := by
    intro he
    obtain ⟨P,hP⟩ := plan_of_allocation p q he
    exact (h P).ne hP.symm
  obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_point_closed
    ((convex_stdSimplex ℝ _).linear_image (allocation p q))
    (((isCompact_stdSimplex ℝ _).image (allocation p q).continuous_of_finiteDimensional).isClosed) hs
  have hp (P : Plan n m) := hb _ (mem_image_of_mem _ (plan_simplex P))
  rw [dual_proposal] at hf
  refine ⟨rowDual f,colDual f,multiplier f,b,?_,hf,?_⟩
  · obtain ⟨P⟩ := (inferInstance : Nonempty (Plan n m))
    have hu := hp P
    rw [plan_allocation,dual_proposal] at hu
    by_contra! hle
    linarith [mul_le_mul_of_nonpos_left (h P).le hle]
  · intro i j
    have hu := hb _ (mem_image_of_mem _ (single_mem_stdSimplex ℝ (i,j)))
    rwa [atom_allocation,dual_atom] at hu

end Gases.RingGas.Maxwell
