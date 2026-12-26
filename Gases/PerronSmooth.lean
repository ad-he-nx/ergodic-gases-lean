module

public import Gases.PerronLift
public import Gases.PerronRegular
public import Gases.PerronDerivative

@[expose] public section
/-! Continuously differentiable local stable and unstable curves of the
lifted geodesic flow with uniform estimates, including a Lipschitz bound
for their derivatives. -/
noncomputable section
namespace Gases.Surface
open ODE Real Set Metric Filter Topology Perron
open scoped NNReal ContDiff BoundedContinuousFunction

variable {P F : ℝ → ℝ → ℝ} {e t σ : ℝ} {Φ : ℝ → State → State}
    {p v : State} {r η C L : ℝ}

lemma unit_linearizes (g : GeometricConclusions F Φ) (hL : 0 < L)
    (hjac : ∀ p q, ‖fderiv ℝ (Φ σ) p - fderiv ℝ (Φ σ) q‖ ≤ L * ‖p-q‖)
    (p : State) (η : ℝ) (w : ℕ →ᵇ State) :
    ∃ D, Linearizes η L (unitDifference Φ p σ) (unitDerivative Φ p σ) w D := by
  let f := Φ σ
  let q (j : ℕ) := Φ (σ*j) p
  let G (j : ℕ) := fderiv ℝ f (q j + orbit η w j)
  let A (j : ℕ) := fderiv ℝ f (q j)
  refine ⟨fun j => G j - A j,?_,?_⟩
  · intro j a
    have H : ‖G j - A j‖ ≤ L * ‖orbit η w j‖ := by
      simpa only [add_sub_cancel_left] using! hjac (q j + orbit η w j) (q j)
    exact ((G j - A j).le_opNorm a).trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))
  · intro z j
    have H := taylor_lip hL.le (g.flow.diff σ) hjac (q j + orbit η w j) (orbit η (z-w) j) 0
    simp only [add_zero,sub_self,map_zero,sub_zero,norm_zero,max_eq_left (norm_nonneg _)] at H
    rw [sq,← mul_assoc]
    refine le_trans (le_of_eq ?_) H
    change ‖(f (q j + orbit η z j) - f (q j) - A j (orbit η z j)) -
      (f (q j + orbit η w j) - f (q j) - A j (orbit η w j)) -
      (G j - A j) (orbit η (z-w) j)‖ =
      ‖f (q j + orbit η w j + orbit η (z-w) j) - f (q j + orbit η w j) -
        G j (orbit η (z-w) j)‖
    rw [← orbit_sub,add_assoc (q j),add_sub_cancel,ContinuousLinearMap.sub_apply,
      map_sub (A j)]
    congr 1
    abel

theorem stable_arc_C1 (_d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (dir : σ^2 = 1) (hv : ‖v‖ = 1) (h : LinearInput Φ p v σ) :
    ∃ (r c C : ℝ) (γ γ' : ℝ → State), StableArc Φ p v σ r c C γ ∧
      ArcRegular r C γ γ' ∧ ContDiffOn ℝ 1 γ (Ioo (-r) r) := by
  obtain ⟨η,K,B,D,H⟩ := h
  obtain ⟨L,hL,hb⟩ := geodesic_unit_bounds g
  have hjac := (hb σ (signed_unit_abs dir).le).2.2
  have hp : Perron.Bounds η K L (unitDifference Φ p σ) (unitDerivative Φ p σ) B D :=
    ⟨H.eta,H.k,hL,by simp [unitDifference],fun n =>
      taylor_lip hL.le (g.flow.diff σ) hjac (Φ (σ*n) p),
      H.split,H.forward,H.backward,H.stable,H.other⟩
  obtain ⟨r,C,A,u,z,hu,hA,ht⟩ := hp.regular_family (unit_linearizes g hL hjac p η) hv
  let R := min (r/2) ((1/2)/C)
  let M := max C (max (L*C*exp (2*η)) (2*A))
  have hr : 0 < R := lt_min (half_pos hu.radius) (div_pos (by norm_num) hu.constant)
  have hr' : R < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hu.radius)
  have hr'' : R ≤ min r ((1/2)/C) := le_min hr'.le (min_le_right _ _)
  have hc : 0 < 2*η := mul_pos two_pos H.eta
  have hC : C ≤ M := le_max_left _ _
  have hM : 0 < M := hu.constant.trans_le hC
  have hL' : L*C*exp (2*η) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hA' : 2*A ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have reg : ArcRegular R M (arcCandidate p v u) z := by
    refine regular_of_remainder hA ?_ hr' hA'
    intro s t hs ht'
    rw [arcCandidate,arcCandidate,add_sub_add_left_eq_sub]
    exact ht s t hs ht'
  refine ⟨R,2*η,M,arcCandidate p v u,z,?_,reg,reg.smooth hM⟩
  refine ⟨hr,hc,hM,?_,
    fun _ _ hs ht => arc_lower hv H.fixed hu (hs.trans hr'') (ht.trans hr''),?_,?_⟩
  · simp [arcCandidate,hu.origin]
  · intro s t hs ht
    exact (arc_tangent hv H.fixed hu (hs.trans hr'.le) (ht.trans hr'.le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (abs_nonneg _))
  · intro s t hs ht z hz
    refine (continuous_estimate g dir hL (fun s hs => (hb s hs).1) hu.constant H.eta
      (abs_nonneg (s-t)) (arc_estimate g hv hu (hs.trans hr'.le) (ht.trans hr'.le)) z hz).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL'
      (exp_pos _).le) (abs_nonneg _)

end Gases.Surface
