module

public import Gases.ProjectNull
public import Gases.NullArc
public import Gases.FiberTracks

@[expose] public section
/-! Transporting transversal arcs in the lift. The time and the deck
translation are fixed before discarding a null set. -/
noncomputable section
namespace Gases.AC
open MeasureTheory Set Real Topology Filter Surface Pole ODE Metric
open scoped ENNReal NNReal

variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ ε B k h r b L : ℝ}
  {p v w : State} {N : ℕ} {γ V : ℝ → State}

def transfer (Φ : ℝ → State → State) (σ : ℝ) (n : ℕ) (w y : State) :=
  Φ (σ*n) y + w

lemma transfer_contact (g : GeometricConclusions F Φ) {y v : State} (hw : proj N w = 0)
    (hv : v ≠ 0) (hc : contact F y v = 0) (a : ℝ) :
    liftT Φ y v a ≠ 0 ∧ contact F (Φ a y + w) (liftT Φ y v a) = 0 := by
  constructor
  · intro hn
    have H := g.flow.undo y v a
    rw [show fderiv ℝ (Φ a) y v = 0 from hn,map_zero] at H
    exact hv H.symm
  · have eq : proj N (Φ a y + w) = proj N (Φ a y) := by rw [proj_add,hw,add_zero]
    exact (congrArg Prod.fst ((g.equivariant (liftT Φ y v a)).compatible eq)).trans
      ((g.invariant y v a).trans hc)

lemma parameter_null (g : GeometricConclusions F Φ)
    (side : LongSide F Φ p σ h r b L γ V) (n : ℕ) (hw : proj N w = 0)
    {A : Set State} (ha : DropsNull A) :
    volume {s ∈ Icc 0 b | ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| ≤ d →
      Φ t (transfer Φ σ n w (γ s)) ∈ A} = 0 := by
  apply arc_null (γ := fun s => transfer Φ σ n w (γ s)) g _ ha
  rintro s ⟨hs,d,hd,H⟩
  have a := transfer_contact g hw (side.regular s hs) (side.contact_zero s hs) (σ*n)
  refine ⟨_,?_,a.1,a.2,d,hd,H⟩
  exact (((g.flow.diff (σ*n) (γ s)).hasFDerivAt.comp_hasDerivAt s
    (side.deriv s hs)).add_const w)

lemma iter_lip (g : GeometricConclusions F Φ) (dir : σ^2 = 1) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y, ‖Φ (σ*n) x - Φ (σ*n) y‖ ≤ C * ‖x-y‖ := by
  obtain ⟨D,hd,M⟩ := geodesic_unit_bounds g
  induction n with
  | zero =>
    exact ⟨1,le_rfl,fun x y => by simp [g.flow.start]⟩
  | succ n ih =>
    obtain ⟨C,hC,H⟩ := ih
    refine ⟨max 1 (D*C),le_max_left _ _,fun x y => ?_⟩
    rw [Nat.cast_succ,mul_add,mul_one,add_comm,← g.flow.action,← g.flow.action]
    apply ((M σ (signed_unit_abs dir).le).1 _ _).trans
    apply (mul_le_mul_of_nonneg_left (H x y) hd.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

lemma time_lip (g : GeometricConclusions F Φ) (a : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y, ‖Φ a x - Φ a y‖ ≤ C * ‖x-y‖ := by
  let n := ⌊|a|⌋₊
  obtain ⟨σ,dir,E⟩ : ∃ σ : ℝ, σ^2=1 ∧ a=σ*|a| := by
    rcases le_total 0 a with ha|ha
    · exact ⟨1,by norm_num,by rw [abs_of_nonneg ha,one_mul]⟩
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos ha]; ring⟩
  have hσ : |a - σ*n| ≤ 1 := by
    rw [show a-σ*n = σ*(|a|-n) by linarith,abs_mul,signed_unit_abs dir,one_mul,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (abs_nonneg _)))]
    linarith [show |a| < (n:ℝ)+1 from Nat.lt_floor_add_one _]
  obtain ⟨C,_,H⟩ := iter_lip g dir n
  obtain ⟨D,hd,M⟩ := geodesic_unit_bounds g
  refine ⟨max 1 (D*C),le_max_left _ _,fun x y => ?_⟩
  have m := (M (a-σ*n) hσ).1 (Φ (σ*n) x) (Φ (σ*n) y)
  rw [g.flow.action,g.flow.action,sub_add_cancel] at m
  apply (m.trans (mul_le_mul_of_nonneg_left (H x y) hd.le)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end Gases.AC
