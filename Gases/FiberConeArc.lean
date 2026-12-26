module

public import Gases.FiberSplitting

@[expose] public section
/-! Stable and unstable cones in the frame based at one fixed phase
point. A parametrized arc may deviate slightly from unit speed in
its principal coordinate. All estimates concern secants. -/
noncomputable section
namespace Gases.Surface
open Set Real ODE Topology Metric Filter

def coord (F : ℝ → ℝ → ℝ) (p : State) (d : ℝ) : State →L[ℝ] ℝ :=
  jLin F p - d • rLin F p

lemma coord_apply (F : ℝ → ℝ → ℝ) (p : State) (d : ℝ) (x : State) :
    coord F p d x = J F p x - d * R F p x := rfl

def crossChart (F : ℝ → ℝ → ℝ) (p : State) : State →L[ℝ] State :=
  ((coord F p 1).prod (-coord F p (-1))).prod (-contactLin F p)

lemma crossChart_apply (F : ℝ → ℝ → ℝ) (p x : State) :
    crossChart F p x = ((coord F p 1 x,-coord F p (-1) x),-contact F p x) := rfl

lemma crossChart_zero (F : ℝ → ℝ → ℝ) (p x : State) (h : crossChart F p x = 0) : x = 0 := by
  have a : coord F p 1 x = 0 := congrArg (fun z => z.1.1) h
  have b : -coord F p (-1) x = 0 := congrArg (fun z => z.1.2) h
  have c : -contact F p x = 0 := congrArg Prod.snd h
  rw [coord_apply] at a b
  apply frame_ext (F := F) (x := p)
  · simpa only [neg_eq_zero,show contact F p 0 = 0 from (contactLin F p).map_zero] using! c
  · rw [show J F p 0 = 0 from (jLin F p).map_zero]; linarith
  · rw [show R F p 0 = 0 from (rLin F p).map_zero]; linarith

lemma crossChart_vector (F : ℝ → ℝ → ℝ) (p : State) :
    crossChart F p (vector F unitRate p) = (0,-1) := by
  simp [crossChart_apply,coord_apply,J_flow,R_flow,transverse]

structure ConeArc (F : ℝ → ℝ → ℝ) (p : State) (d κ ε M r : ℝ) (γ : ℝ → State) : Prop where
  own : ∀ s t, |s| ≤ r → |t| ≤ r → |coord F p d (γ s - γ t) - (s-t)| ≤ ε * |s-t|
  cross : ∀ s t, |s| ≤ r → |t| ≤ r → |coord F p (-d) (γ s - γ t)| ≤ κ * |s-t|
  center : ∀ s t, |s| ≤ r → |t| ≤ r → |contact F p (γ s - γ t)| ≤ ε * |s-t|
  lip : ∀ s t, |s| ≤ r → |t| ≤ r → ‖γ s - γ t‖ ≤ M * |s-t|

lemma state_norm_le {z : State} {r : ℝ} :
    ‖z‖ ≤ r ↔ |z.1.1| ≤ r ∧ |z.1.2| ≤ r ∧ |z.2| ≤ r := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,and_assoc]

variable {F : ℝ → ℝ → ℝ} {p : State} {κ ε M r : ℝ} {γ δ : ℝ → State}

lemma ConeArc.linear_defect (st : ConeArc F p 1 κ ε M r γ)
    (un : ConeArc F p (-1) κ ε M r δ) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (z z' : State) (hz : ‖z‖ ≤ r) (hz' : ‖z'‖ ≤ r) :
    ‖(z-z') - crossChart F p
      ((γ z.1.1 - γ z'.1.1) - (δ z.1.2 - δ z'.1.2) - (z.2-z'.2) • vector F unitRate p)‖ ≤
      (κ + 2*ε) * ‖z-z'‖ := by
  obtain ⟨a,b,_⟩ := state_norm_le.mp hz
  obtain ⟨c,d,_⟩ := state_norm_le.mp hz'
  have ha : |z.1.1 - z'.1.1| ≤ ‖z-z'‖ := ((state_norm_le (z:=z-z')).mp le_rfl).1
  have hb : |z.1.2 - z'.1.2| ≤ ‖z-z'‖ := ((state_norm_le (z:=z-z')).mp le_rfl).2.1
  have a₁ := (st.own _ _ a c).trans (mul_le_mul_of_nonneg_left ha he)
  have a₂ := (st.cross _ _ a c).trans (mul_le_mul_of_nonneg_left ha hk)
  have a₃ := (st.center _ _ a c).trans (mul_le_mul_of_nonneg_left ha he)
  have b₁ := (un.own _ _ b d).trans (mul_le_mul_of_nonneg_left hb he)
  have b₂ := (un.cross _ _ b d).trans (mul_le_mul_of_nonneg_left hb hk)
  have b₃ := (un.center _ _ b d).trans (mul_le_mul_of_nonneg_left hb he)
  rw [neg_neg] at b₂
  rw [map_sub,map_sub,map_smul,crossChart_vector,crossChart_apply,crossChart_apply,state_norm_le]
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,
    smul_eq_mul,mul_zero,mul_neg_one]
  have h₀ := mul_nonneg he (norm_nonneg (z-z'))
  have h₁ := mul_nonneg hk (norm_nonneg (z-z'))
  refine ⟨abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · constructor <;> linarith only [(abs_le.mp a₁).1,(abs_le.mp a₁).2,
      (abs_le.mp b₂).1,(abs_le.mp b₂).2,h₀]
  · constructor <;> linarith only [(abs_le.mp a₂).1,(abs_le.mp a₂).2,
      (abs_le.mp b₁).1,(abs_le.mp b₁).2,h₀]
  · constructor <;> linarith only [(abs_le.mp a₃).1,(abs_le.mp a₃).2,
      (abs_le.mp b₃).1,(abs_le.mp b₃).2,h₁]

end Gases.Surface
