module

public import PairSums.SmallDisk
public import PairSums.Periodize
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PairSums
open Real Set
open scoped ContDiff
set_option maxHeartbeats 600000
variable {a C : ℝ} {u v w : Plane}

variable {m m₁ m₂ m₃ : ℝ} {B : Plane →ₗ[ℝ] Triple}

/-- A common smooth even periodic pair potential works in a small disk.
The center used here is the coincident configuration. -/
theorem equal_example (hm : 0 < m) (hB : Frame m m m B) (ha : 0 < a) (hs : a < m/2)
    (C : ℝ) :
    ∃ V : ℝ → ℝ, ContDiff ℝ ∞ V ∧ Function.Periodic V (2*π) ∧ (∀ t, V (-t) = V t) ∧
      Through 2 (fun X => pairJacobi 0 V V V (B X)) C a ∧
      ¬ Same 3 (fun X => pairJacobi 0 V V V (B X)) C a := by
  let g := Extension.extend (poly C a m)
  have hg : ContDiff ℝ ∞ g := Extension.smooth (poly_smooth C a m)
  have hh : Function.Periodic g (2*π) := Extension.periodic _
  refine ⟨-g,hg.neg,fun x => congrArg Neg.neg (hh x),?_,?_,?_⟩
  · intro t
    simp only [Pi.neg_apply,g,Extension.extend,cos_neg,sin_neg,arcsin_neg,poly,
      neg_sq,show (-arcsin (sin t))^4 = (arcsin (sin t))^4 by ring]
  · have eq := pairJacobi_chart B 0 0 (-g) (-g) (-g)
    simp only [zero_add,neg_neg,show offsets 0 = 0 by simp [offsets]] at eq
    rw [eq]
    exact local_matching hm hB ha hs (fun _ hx => Extension.agrees _ (Ioo_subset_Icc_self hx))
  · simpa only [zero_add] using!
      (local_obstruction ha hm hm hm hB 0 0 C hg.neg hg.neg hg.neg).1

theorem sharp (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hB : Frame m₁ m₂ m₃ B) (ha : 0 < a) (hs : a < m₁/2) (C : ℝ) :
    (∃ V : ℝ → ℝ, ContDiff ℝ ∞ V ∧ Function.Periodic V (2*π) ∧ (∀ t, V (-t) = V t) ∧
      Through 2 (fun X => pairJacobi 0 V V V (B X)) C a ∧
      ¬ Same 3 (fun X => pairJacobi 0 V V V (B X)) C a) ↔ m₁ = m₂ ∧ m₂ = m₃ := by
  constructor
  · rintro ⟨V,hV,_,_,H,_⟩
    apply (local_obstruction ha h₁ h₂ h₃ hB 0 0 C hV hV hV).2
    simpa only [zero_add] using! H 2 le_rfl
  · rintro ⟨rfl,rfl⟩
    exact equal_example h₁ hB ha hs C

end PairSums
