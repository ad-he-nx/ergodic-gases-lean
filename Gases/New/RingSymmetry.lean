module

public import Gases.New.RingPermutation
public import Gases.New.RingHarmonics

@[expose] public section
/-! Permuting the particles intertwines the flow, preserves the complex
harmonics, and transports projected preparation balls exactly. -/
noncomputable section
namespace Gases.RingGas
open Set Metric
variable {n : ℕ} {κ : ℝ}

lemma relabel_acc (κ : ℝ) (σ : Equiv.Perm (Fin n)) (x : Vec n) :
    acc κ (x ∘ σ) = acc κ x ∘ σ := by
  funext i
  exact congrArg ((n:ℝ)⁻¹ * ·) (Equiv.sum_comp σ (fun j => K κ (x (σ i) - x j)))

lemma relabel_flow [NeZero n] (hk : Small κ) (σ : Equiv.Perm (Fin n))
    (p : State n) (t : ℝ) :
    flow hk t (p.1 ∘ σ,p.2 ∘ σ) = ((flow hk t p).1 ∘ σ,(flow hk t p).2 ∘ σ) := by
  let γ := fun s => ((flow hk s p).1 ∘ σ,(flow hk s p).2 ∘ σ)
  have h := trajectory hk p
  have H : Motion κ γ := by
    constructor
    · exact fun s => hasDerivAt_pi.mpr fun i => h.x s (σ i)
    intro s
    simp only [γ,relabel_acc]
    exact hasDerivAt_pi.mpr fun i => h.v s (σ i)
  simpa only [γ,flow_zero] using! ((flow_complete hk).unique (motion_iff.mp H) t).symm

lemma relabel_physical [NeZero n] (hk : Small κ) (σ : Equiv.Perm (Fin n))
    (p : Gas n) (t : ℝ) : physical hk t (relabel σ p) = relabel σ (physical hk t p) := by
  change cover (flow hk t ((sectionMap p).1 ∘ σ,(sectionMap p).2 ∘ σ)) = _
  rw [relabel_flow]
  rfl

lemma relabel_Z (σ : Equiv.Perm (Fin n)) (p : Gas n) (k : ℕ) :
    Z (relabel σ p) k = Z p k :=
  congrArg ((((n:ℝ)⁻¹ : ℝ) : ℂ) * ·) (Equiv.sum_comp σ
    (fun i => Complex.exp (((k * lift p.1 i : ℝ) : ℂ) * Complex.I)))

private lemma permute_norm_le (σ : Equiv.Perm (Fin n)) (x y : Vec n) :
    ‖x ∘ σ - y ∘ σ‖ ≤ ‖x-y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (x-y) (σ i)

private lemma relabel_ball_forward (σ : Equiv.Perm (Fin n)) {p : Gas n}
    {x : State n} {a : ℝ} (h : p ∈ cover '' ball x a) :
    relabel σ p ∈ cover '' ball (x.1 ∘ σ,x.2 ∘ σ) a := by
  obtain ⟨y,hy,rfl⟩ := h
  refine ⟨(y.1 ∘ σ,y.2 ∘ σ),?_,rfl⟩
  simp only [mem_ball,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub] at hy ⊢
  exact lt_of_le_of_lt (max_le_max (permute_norm_le σ _ _) (permute_norm_le σ _ _)) hy

lemma relabel_ball (σ : Equiv.Perm (Fin n)) (p : Gas n) (x : State n) (a : ℝ) :
    relabel σ p ∈ cover '' ball (x.1 ∘ σ,x.2 ∘ σ) a ↔ p ∈ cover '' ball x a := by
  refine ⟨fun h => ?_,relabel_ball_forward σ⟩
  simpa [relabel,Function.comp_def] using! relabel_ball_forward σ.symm h

end Gases.RingGas
