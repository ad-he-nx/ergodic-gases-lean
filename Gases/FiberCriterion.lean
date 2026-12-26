module

public import Gases.FiberFrame
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
/-! A quantitative intersection criterion using contraction in the
three-dimensional parameter box. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter
open scoped NNReal

lemma crossing_criterion (T : State →L[ℝ] State) (A : State → State)
    (ht : ∀ x, T x = 0 → x = 0) {r k L : ℝ} (hr : 0 < r) (hk : k ∈ Ico 0 1)
    (hL : ‖T‖ ≤ L)
    (h₀ : ‖T (A 0)‖ ≤ (1-k)*r)
    (h : ∀ z z', ‖z‖ ≤ r → ‖z'‖ ≤ r →
      ‖(z-z') - T (A z - A z')‖ ≤ k * ‖z-z'‖) :
    (∃ z, ‖z‖ ≤ r ∧ A z = 0) ∧
      ∀ z z', ‖z‖ ≤ r → ‖z'‖ ≤ r → ‖z-z'‖ ≤ (L/(1-k)) * ‖A z - A z'‖ := by
  let f (z : State) := z - T (A z)
  have he (z z') (hz : ‖z‖ ≤ r) (hz' : ‖z'‖ ≤ r) :
      ‖f z - f z'‖ ≤ k * ‖z-z'‖ := by
    rw [show f z - f z' = (z-z') - T (A z - A z') by unfold f; rw [map_sub]; abel]
    exact h z z' hz hz'
  constructor
  · let B := closedBall (0:State) r
    have mem {z : State} : z ∈ B ↔ ‖z‖ ≤ r := by simp [B]
    have h₀' : ‖f 0‖ ≤ (1-k)*r := by simpa [f] using! h₀
    have hf : MapsTo f B B := by
      intro z hz
      have hb := he z 0 (mem.mp hz) (by simpa using! hr.le)
      rw [sub_zero] at hb
      exact mem.mpr (by linarith [norm_sub_norm_le (f z) (f 0),
        mul_le_mul_of_nonneg_left (mem.mp hz) hk.1])
    letI : CompleteSpace B := isClosed_closedBall.completeSpace_coe
    letI : Nonempty B := ⟨⟨0,mem_closedBall_self hr.le⟩⟩
    let F : B → B := fun z => ⟨f z,hf z.2⟩
    have hc : ContractingWith (⟨k,hk.1⟩ : ℝ≥0) F := by
      refine ⟨hk.2,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      change dist (f x) (f y) ≤ k * dist (x:State) (y:State)
      rw [dist_eq_norm,dist_eq_norm]
      exact he x y (mem.mp x.2) (mem.mp y.2)
    let z := hc.fixedPoint F
    have e : f z = z := congrArg Subtype.val hc.fixedPoint_isFixedPt
    exact ⟨z,mem.mp z.2,ht _ (sub_eq_self.mp e)⟩
  · intro z z' hz hz'
    have hb := h z z' hz hz'
    have a := (T.le_opNorm (A z-A z')).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hk.2)]
    linarith [norm_sub_norm_le (z-z') (T (A z-A z'))]

end Gases.Surface
