module

public import Gases.New.RingModes

@[expose] public section
/-! Backward evolution and forward stability (§6). A terminal matching argument
using a weighted maximum on a compact interval replaces the contraction mapping.
We solve only the true Hamiltonian ODE, at all times. -/
noncomputable section
namespace Gases.RingGas
open Real Set
variable {n : ℕ} {κ T : ℝ}

def free (p : State n) (s : ℝ) : State n := (p.1 + s • p.2,p.2)
@[simp] lemma free_zero (p : State n) : free p 0 = p := by simp [free]

private lemma reversed_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hz : f T = 0)
    (hb : ∀ t ∈ Icc 0 T, ‖f' t‖ ≤ C * exp (-t)) :
    ∀ t ∈ Icc 0 T, ‖f t‖ ≤ C * exp (-t) := by
  let g (t : ℝ) := f (-t)
  have he (t : ℝ) : HasDerivAt g (-f' (-t)) t := by
    simpa only [g,Function.comp_def,neg_smul,one_smul] using! (hd (-t)).scomp t (hasDerivAt_id' t).neg
  have B (t : ℝ) : HasDerivAt (fun s => C * exp s) (C * exp t) t :=
    (Real.hasDerivAt_exp t).const_mul C
  have h0 : ‖g (-T)‖ ≤ C * exp (-T) := by simp [g,hz]; positivity
  have h (s : ℝ) (hs : s ∈ Ico (-T) 0) : ‖-f' (-s)‖ ≤ C * exp s := by
    simpa using! hb (-s) ⟨neg_nonneg.mpr hs.2.le,neg_le.mp hs.1⟩
  intro t ht
  have hr := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s _ => (he s).continuousAt.continuousWithinAt)
    (fun s _ => (he s).hasDerivWithinAt) h0 B h
    (show -t ∈ Icc (-T) 0 from ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩)
  simpa only [g,neg_neg] using! hr

lemma max_envelope {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hT : 0 ≤ T)
    (hc : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Icc 0 T, ‖f t‖ ≤ M * exp (-t)) ∧
      ∀ C : ℝ, (∀ t ∈ Icc 0 T, ‖f t‖ ≤ C * exp (-t)) → M ≤ C := by
  let g (t : ℝ) := ‖f t‖ * exp t
  have hg : Continuous g := hc.norm.mul continuous_exp
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hg.continuousOn
  have e (t C : ℝ) : ‖f t‖ ≤ C * exp (-t) ↔ g t ≤ C := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact ⟨g s,by unfold g; positivity,fun t ht => (e _ _).mpr (hm ht),
    fun C hC => (e _ _).mp (hC s hs)⟩

variable [NeZero n]

theorem backward_estimate (hk : Small κ) (hT : 0 ≤ T) (z : State n)
    {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ t ∈ Icc 0 T, ‖acc κ (free z t).1‖ ≤ 9/10*A*exp (-t))
    {γ : ℝ → State n} (hg : Motion κ γ) (hend : γ T = free z T) :
    ∀ t ∈ Icc 0 T, ‖γ t - free z t‖ ≤ A * exp (-t) := by
  let d (s : ℝ) := (γ s).1 - (free z s).1
  let v (s : ℝ) := (γ s).2 - z.2
  have hd (s : ℝ) : HasDerivAt d (v s) s := by
    have hc : HasDerivAt (fun t : ℝ => z.1 + t • z.2) z.2 s := by
      simpa using! ((hasDerivAt_id' s).smul_const z.2).const_add z.1
    exact (hg.dx s).sub hc
  have hv (s : ℝ) : HasDerivAt v (acc κ (γ s).1) s := (hg.dv s).sub_const z.2
  have hd0 : d T = 0 := by simp [d,hend]
  have hv0 : v T = 0 := by simp [v,hend,free]
  obtain ⟨M,hM,hmax,hbest⟩ := max_envelope hT
    (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt)
  have bound (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖acc κ (γ s).1‖ ≤ (1/10*M + 9/10*A)*exp (-s) := by
    have he := acc_lip κ (γ s).1 (free z s).1
    have hm : 10 * |κ| * ‖d s‖ ≤ 1/10*(M * exp (-s)) :=
      mul_le_mul (by linarith [hk.abs_le]) (hmax _ hs) (norm_nonneg _) (by norm_num)
    have hl := norm_sub_norm_le (acc κ (γ s).1) (acc κ (free z s).1)
    change _ ≤ 10 * |κ| * ‖d s‖ at he
    linarith [hf s hs]
  have hpos : 0 ≤ 1/10*M + 9/10*A := by positivity
  have hvb := reversed_bound hpos hv hv0 bound
  have hdb := reversed_bound hpos hd hd0 hvb
  have hle : 1/10*M + 9/10*A ≤ A := by linarith [hbest _ hdb]
  intro s hs
  rw [Prod.norm_def]
  exact (max_le (hdb s hs) (hvb s hs)).trans (mul_le_mul_of_nonneg_right hle (exp_pos _).le)

/-- Match the free data at the terminal time by choosing the initial condition.
No intervention in the dynamics occurs after time zero. -/
def startFrom (hk : Small κ) (z : State n) (T : ℝ) := flow hk (-T) (free z T)

theorem exact_matching (hk : Small κ) (z : State n) (T : ℝ) :
    flow hk T (startFrom hk z T) = free z T := by simp [startFrom,flow_add]

theorem terminal_in_shell (hk : Small κ) {z : State n} (he : free z T ∈ shell κ n) :
    startFrom hk z T ∈ shell κ n := flow_shell hk _ he

theorem terminal_estimate (hk : Small κ) (hT : 0 ≤ T) {z : State n}
    {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ t ∈ Icc 0 T, ‖acc κ (free z t).1‖ ≤ 9/10*A*exp (-t)) :
    ∀ t ∈ Icc 0 T, ‖flow hk t (startFrom hk z T) - free z t‖ ≤ A * exp (-t) :=
  backward_estimate hk hT z hA hf (trajectory hk _) (exact_matching hk _ _)

lemma neighborhood_estimate (hk : Small κ) (hT : 0 ≤ T) {z p : State n}
    {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ t ∈ Icc 0 T, ‖acc κ (free z t).1‖ ≤ 9/10*A*exp (-t))
    (hp : ‖p - startFrom hk z T‖ ≤ exp (-2*T)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖flow hk t p - free z t‖ ≤ (A+1) * exp (-t) := by
  have he := flow_stability hk ht.1 p (startFrom hk z T)
  have hh : ‖p - startFrom hk z T‖ * exp t ≤ exp (-t) := by
    apply (mul_le_mul_of_nonneg_right hp (exp_pos t).le).trans
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [ht.2])
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flow hk t (startFrom hk z T)) _).trans ?_
  linarith [terminal_estimate hk hT hA hf t ht]

lemma mode_error {p q : State n} (k θ : ℝ) :
    |mode p.1 k θ - mode q.1 k θ| ≤ |k| * ‖p-q‖ := by
  apply (mode_lip _ _ _ _).trans
  rw [Prod.norm_def]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)

/-- It suffices to check a condition on two finite trigonometric sums of
*free* particles. The conclusions concern the nonlinearly interacting ones. -/
theorem free_mode_criterion (hk : Small κ) (hT : 0 ≤ T) {z : State n}
    {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc 0 T, ∀ θ, |mode (free z t).1 1 θ| ≤ B * exp (-t))
    (hg : ∀ t ∈ Icc 0 T, ∀ θ, mode (free z t).1 2 θ = 0) :
    (∀ t ∈ Icc 0 T, ‖flow hk t (startFrom hk z T) - free z t‖ ≤ 2*κ*B*exp (-t)) ∧
    ∀ p : State n, ‖p - startFrom hk z T‖ ≤ exp (-2*T) →
    ∀ t ∈ Icc 0 T, ‖flow hk t p - free z t‖ ≤ (2*κ*B+1)*exp (-t) ∧
      ∀ θ, |mode (flow hk t p).1 1 θ| + |mode (flow hk t p).1 2 θ| ≤
        (B + 3*(2*κ*B+1)) * exp (-t) := by
  have hk0 := hk.1
  have hf' (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖acc κ (free z t).1‖ ≤ 9/10*(2*κ*B)*exp (-t) := by
    apply (acc_modes_bound κ _ (b := 0) (hf t ht)
      (fun θ => by simp [hg t ht θ]) (by positivity) le_rfl).trans
    rw [abs_of_pos hk0]
    linarith [show 0 ≤ κ*B*exp (-t) by positivity]
  refine ⟨terminal_estimate hk hT (by positivity) hf',?_⟩
  intro p hp t ht
  have he := neighborhood_estimate hk hT (by positivity) hf' hp t ht
  refine ⟨he,?_⟩
  intro θ
  have h1 := mode_error (p := flow hk t p) (q := free z t) 1 θ
  have h2 := mode_error (p := flow hk t p) (q := free z t) 2 θ
  rw [hg t ht θ,sub_zero] at h2
  norm_num at h1 h2
  have hb := abs_sub_abs_le_abs_sub (mode (flow hk t p).1 1 θ) (mode (free z t).1 1 θ)
  linarith [hf t ht θ]

end Gases.RingGas
