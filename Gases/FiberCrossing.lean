module

public import Gases.FiberConeArc
public import Gases.FiberCriterion
public import Gases.FiberLocal

@[expose] public section
/-! Local intersections of two long, transverse arcs up to time shift.
The Lipschitz estimate controls the crossing parameters, including the
shift, by errors in the intersection equation. -/
noncomputable section
namespace Gases.Surface
open Set Real ODE Topology Metric Filter

def crossingGap (Φ : ℝ → State → State) (γ δ : ℝ → State) (z : State) :=
  γ z.1.1 - Φ z.2 (δ z.1.2)

structure Crosses (Φ : ℝ → State → State) (r K : ℝ) (γ δ : ℝ → State) : Prop where
  exists_crossing : ∃ z : State, ‖z‖ ≤ r ∧ γ z.1.1 = Φ z.2 (δ z.1.2)
  estimate : ∀ z z', ‖z‖ ≤ r → ‖z'‖ ≤ r →
    ‖z-z'‖ ≤ K * ‖crossingGap Φ γ δ z - crossingGap Φ γ δ z'‖

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State} {p : State}
  {κ ε M r ρ K : ℝ} {γ δ : ℝ → State}

lemma Crosses.unique (h : Crosses Φ r K γ δ) {z z' : State} (a : ‖z‖ ≤ r) (b : ‖z'‖ ≤ r)
    (e : γ z.1.1 = Φ z.2 (δ z.1.2)) (e' : γ z'.1.1 = Φ z'.2 (δ z'.1.2)) : z = z' := by
  simpa only [crossingGap,e,e',sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero]
    using h.estimate z z' a b

lemma cone_contraction (st : ConeArc F p 1 κ ε M r γ)
    (un : ConeArc F p (-1) κ ε M r δ) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (shift : ∀ s t u v : ℝ, |s| ≤ r → |t| ≤ r → |u| ≤ r → |v| ≤ r →
      ‖crossChart F p (Φ s (δ u) - Φ t (δ v) - (δ u - δ v) - (s-t) • vector F unitRate p)‖ ≤
        ε * max |u-v| |s-t|)
    (z z' : State) (hz : ‖z‖ ≤ r) (hz' : ‖z'‖ ≤ r) :
    ‖(z-z') - crossChart F p (crossingGap Φ γ δ z - crossingGap Φ γ δ z')‖ ≤
      (κ+3*ε) * ‖z-z'‖ := by
  have H := st.linear_defect un hk he z z' hz hz'
  obtain ⟨_,u,s⟩ := state_norm_le.mp hz
  obtain ⟨_,v,t⟩ := state_norm_le.mp hz'
  obtain ⟨_,a,b⟩ := (state_norm_le (z:=z-z')).mp le_rfl
  have B := (shift _ _ _ _ s t u v).trans
    (mul_le_mul_of_nonneg_left (max_le a b) he)
  let A := (γ z.1.1 - γ z'.1.1) - (δ z.1.2 - δ z'.1.2) - (z.2-z'.2) • vector F unitRate p
  let D := Φ z.2 (δ z.1.2) - Φ z'.2 (δ z'.1.2) - (δ z.1.2 - δ z'.1.2) -
    (z.2-z'.2) • vector F unitRate p
  have eq : crossingGap Φ γ δ z - crossingGap Φ γ δ z' = A-D := by
    unfold A D crossingGap
    abel
  rw [eq,map_sub,← sub_add]
  exact ((norm_add_le _ _).trans (add_le_add H B)).trans_eq (by ring)

theorem cone_crossing (g : GeometricConclusions F Φ) (p : State)
    (hk : κ ∈ Ico 0 1) (hm : 0 < M) :
    ∃ ε R ρ K : ℝ, 0 < ε ∧ 0 < R ∧ 0 < ρ ∧ 0 < K ∧
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ γ δ : ℝ → State,
        ConeArc F p 1 κ ε M r γ → ConeArc F p (-1) κ ε M r δ →
        ‖γ 0 - p‖ ≤ ρ*r → ‖δ 0 - p‖ ≤ ρ*r → Crosses Φ r K γ δ := by
  let T := crossChart F p
  let L := ‖T‖ + 1
  let ε := (1-κ)/4
  let k := κ + 3*ε
  have he : 0 < ε := div_pos (sub_pos.mpr hk.2) (by norm_num)
  have hc : k ∈ Ico 0 1 := by unfold k ε; constructor <;> linarith [hk.1,hk.2]
  have hL : 0 < L := by unfold L; positivity
  have hT : ‖T‖ ≤ L := (lt_add_one _).le
  have bound (x) : ‖T x‖ ≤ L * ‖x‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  let ρ := (1-k) / (2*L)
  have hρ : 0 < ρ := div_pos (sub_pos.mpr hc.2) (by positivity)
  let η := ε/(L*(M+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨a,ha,hs⟩ := local_flow_slope g p hη
  let R := min 1 (a/(M+ρ+1))
  refine ⟨ε,R,ρ,L/(1-k),he,by unfold R; positivity,hρ,div_pos hL (sub_pos.mpr hc.2),?_⟩
  intro r hr hr' γ δ st un hγ hδ
  have har := (le_div_iff₀ (by positivity : 0 < M+ρ+1)).mp (hr'.trans (min_le_right _ _))
  have ha' : r ≤ a := by linarith [mul_pos hr hm,mul_pos hr hρ]
  have near (u : ℝ) (hu : |u| ≤ r) : δ u ∈ closedBall p a := by
    have H := un.lip u 0 hu (by simpa using! hr.le)
    rw [sub_zero] at H
    rw [mem_closedBall,dist_eq_norm]
    have b := norm_sub_le_norm_sub_add_norm_sub (δ u) (δ 0) p
    linarith [mul_le_mul_of_nonneg_left hu hm.le]
  have shift (s t u v : ℝ) (h₁ : |s| ≤ r) (h₂ : |t| ≤ r) (h₃ : |u| ≤ r) (h₄ : |v| ≤ r) :
      ‖T (Φ s (δ u) - Φ t (δ v) - (δ u - δ v) - (s-t) • vector F unitRate p)‖ ≤
        ε * max |u-v| |s-t| := by
    let B := max |u-v| |s-t|
    have a₁ : ‖δ u - δ v‖ ≤ M*B := (un.lip u v h₃ h₄).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le)
    have a₂ : |s-t| ≤ B := le_max_right _ _
    have a₃ : ‖δ u - δ v‖ + |s-t| ≤ (M+1)*B := by linarith
    have H := hs s t (h₁.trans ha') (h₂.trans ha') _ (near u h₃) _ (near v h₄)
    refine ((bound _).trans (mul_le_mul_of_nonneg_left
      (H.trans (mul_le_mul_of_nonneg_left a₃ hη.le)) hL.le)).trans_eq ?_
    have hM : 0 < M+1 := by positivity
    change L * (ε/(L*(M+1)) * ((M+1)*B)) = ε * B
    field_simp
  have ini : ‖T (crossingGap Φ γ δ 0)‖ ≤ (1-k)*r := by
    have eq : crossingGap Φ γ δ 0 = γ 0 - δ 0 := by simp [crossingGap,g.flow.start]
    rw [eq]
    have h : ‖γ 0 - δ 0‖ ≤ 2*ρ*r := by
      have H := norm_sub_le_norm_sub_add_norm_sub (γ 0) p (δ 0)
      rw [norm_sub_rev p] at H
      linarith
    refine ((bound _).trans (mul_le_mul_of_nonneg_left h hL.le)).trans_eq ?_
    unfold ρ
    field_simp
  obtain ⟨⟨z,hz,hz'⟩,b⟩ := crossing_criterion T (crossingGap Φ γ δ)
    (crossChart_zero F p) hr hc hT ini (cone_contraction st un hk.1 he.le shift)
  exact ⟨⟨z,hz,sub_eq_zero.mp hz'⟩,b⟩

end Gases.Surface
