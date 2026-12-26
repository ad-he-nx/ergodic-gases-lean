module

public import Gases.Transverse

@[expose] public section
/-! Regularity needed for the local holonomy estimate, with an arbitrarily
small exponential loss. The bound is uniform over all directions with a
fixed transversality margin. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ η ε κ k : ℝ}
  {p v w : State} {N : ℕ}

def Transversal (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p v : State) (σ : ℝ) :=
  ∀ ε κ : ℝ, 0 < ε → 0 < κ → ∃ K : ℝ, 1 ≤ K ∧ ∃ a : ℕ → ℝ, ∀ B : ℝ, K ≤ B →
    ∀ x : State, κ * ‖x-p‖ ≤ |area F p (x-p) v| → ShiftControl B ε F (Φ σ) p x a

lemma build_control (g : GeometricConclusions F Φ) (pair : Opposite F Φ p v w σ)
    (he : 0 < η) {B : ℝ} (b : ScaleBounds (sizeAt Φ p v σ) (sizeAt Φ p w σ) η B)
    (hε : 2*η ≤ ε) (hκ : 0 < κ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ a : ℕ → ℝ, ∀ C : ℝ, K ≤ C →
      ∀ x : State, κ * ‖x-p‖ ≤ |area F p (x-p) v| → ShiftControl C ε F (Φ σ) p x a := by
  let U := sizeAt Φ p w σ
  have up : ∀ j, 0 < U j := b.u
  obtain ⟨G,hG,Gb⟩ := normalised_growth g pair he b
  obtain ⟨A,hA,Aa⟩ := transverse_size g pair b hκ
  let K := B + G + A / U 0
  have hB := b.big
  have h0 := up 0
  have i : 0 < A / U 0 := by positivity
  refine ⟨K,by unfold K; linarith,fun j => U j / U 0,?_⟩
  intro C hc x hx
  have c1 : B ≤ C := le_trans (by unfold K; linarith) hc
  have c2 : G ≤ C := le_trans (by unfold K; linarith) hc
  have c3 : A ≤ U 0 * C := (div_le_iff₀' h0).mp (le_trans (by unfold K; linarith) hc)
  have cp := zero_lt_one.trans_le (hB.trans c1)
  have mono {d a : ℝ} (ha : a ≤ C) (hd : d ≤ ε) (j : ℕ) :
      a * exp (d*j) ≤ C * exp (ε*j) :=
    mul_le_mul ha (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (by positivity)))
      (exp_pos _).le cp.le
  refine ⟨fun n => div_pos (up n) h0,div_self h0.ne',?_,?_,?_,?_⟩
  · intro n j jn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((b.ratio n j jn).trans
      (mul_le_mul_of_nonneg_right (mono c1 (by linarith : η ≤ ε) j) (up n).le)) h0.le
  · intro j
    rw [div_le_iff₀' cp,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((b.rise j).trans
      (mul_le_mul_of_nonneg_right c1 (up _).le)) h0.le
  · intro n j jn
    rw [le_div_iff₀ (div_pos (up j) h0),← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Gb n j jn).trans
      (mul_le_mul_of_nonneg_right (mono c2 hε j) (up n).le)) h0.le
  · intro n s
    rw [flow_it g,div_mul_eq_mul_div,div_le_iff₀ cp,div_le_iff₀ h0]
    apply (Aa _ hx n s).trans
    apply (mul_le_mul_of_nonneg_right c3 (norm_nonneg _)).trans_eq
    unfold liftT
    ac_rfl

lemma regular_control (d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (dir : σ^2 = 1) (pair : Opposite (metricLog P t e) Φ p v w σ)
    {h c : ℝ} {S : ℕ → Prop} (r : BG.Regular (orbitK (metricLog P t e) Φ p σ) h c S) :
    Transversal (metricLog P t e) Φ p v σ := by
  intro ε κ he hk
  let a := min c ε
  have ha : 0 < a := lt_min r.rate he
  obtain ⟨B,hb,est⟩ := has_vector_rates d g dir pair (shrink_rate r ha (min_le_left _ _))
  obtain ⟨D,hD,cmp⟩ := frame_comparison d
  have h := div_pos ha (by norm_num : (0:ℝ) < 12)
  obtain ⟨K,b⟩ := bound_scales g dir pair h (zero_lt_one.trans_le hD) cmp hb est
  exact build_control g pair h b (by linarith [show a ≤ ε from min_le_right _ _]) hk

local instance controlCirc : Fact (0 < 2*π) := ⟨by positivity⟩

theorem typical_control [Fact (0 < side N)] (d : Data P t e) (hk : 0 < k)
    (g : GeometricConclusions (metricLog P t e) Φ) (dir : σ^2 = 1) :
    ∀ᵐ x ∂geoVolume (metricLog P t e) k N, x ∈ exterior (metricLog P t e) N →
      ∀ p : State, proj N p = x →
        ∃ v w : State, ‖v‖ = 1 ∧ Opposite (metricLog P t e) Φ p v w σ ∧
          LinearInput Φ p v σ ∧ Transversal (metricLog P t e) Φ p v σ := by
  filter_upwards [typical_rates d hk g dir] with x hx ho p hp
  obtain ⟨h,c,S,r⟩ := hx ho p hp
  obtain ⟨v,w,hv,pair,inp⟩ := dichotomy d g dir ((g.preimage N p).mp (hp.symm ▸ ho)) r
  exact ⟨v,w,hv,pair,inp,regular_control d g dir pair r⟩

end Gases.Surface
