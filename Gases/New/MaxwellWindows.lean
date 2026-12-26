module

public import Gases.Models

public import Gases.New.ScatterProbability
public import Gases.New.MaxwellObservations

@[expose] public section
/-! Uniform convergence over macroscopic time windows, initial states
and a whole class of bounded Lipschitz tests on k distinct labels.
The estimates also apply to zero labels and constant tests. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

open Scattering
variable {κ ε c δ B L : ℝ} {a b d : ℕ → ℝ} {k n : ℕ}

/- The second clause tests the joint law of k labels drawn in order,
uniformly without replacement. -/

def UniformWindow (hk : Small κ) (U : ∀ n : ℕ, Set (Gas n)) (b : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, Tendsto a atTop atTop → (∀ᶠ n in atTop, a n ≤ b n) →
  ∀ k : ℕ, ∀ B L δ : ℝ, 0 < δ →
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ p ∈ U n,
    ∀ t ∈ Icc (a n) (b n), Prediction k B L δ (physical hk t p)

lemma reads_limit (hd : Tendsto d atTop (𝓝 0)) (k : ℕ) (B L : ℝ) :
    Tendsto (fun n : ℕ => ((k:ℝ)*(k-1)/n)*B + k*L*d n) atTop (𝓝 0) := by
  simpa only [zero_mul,mul_zero,add_zero] using!
    ((tendsto_const_div_atTop_nhds_zero_nat ((k:ℝ)*(k-1))).mul_const B).add (hd.const_mul (k*L))

lemma prediction_limit (hd : Tendsto d atTop (𝓝 0)) (k : ℕ) (B L : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ p : Gas n,
    wasserstein equilibrium p ≤ d n → Prediction k B L δ p := by
  filter_upwards [eventually_ge_atTop k,hd.eventually (gt_mem_nhds hδ),
    (reads_limit hd k B L).eventually (gt_mem_nhds hδ)] with n hn hw hi
  intro inst p hp
  refine ⟨hp.trans_lt hw,fun F hF => ?_⟩
  have hl := hF.2.1
  exact (observations_maxwell p hn hF).trans_lt ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (k:ℝ)*L))).trans_lt hi)

lemma inverse_limit (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => 1/(1+a n)) atTop (𝓝 0) := by
  simp only [one_div]
  exact (tendsto_atTop_add_const_left _ _ ha).inv_tendsto_atTop

def logRate (a : ℕ → ℝ) (c ε : ℝ) (n : ℕ) :=
  (n:ℝ)^(-(1/8-c)) + 137*ε/(1+a n)

lemma logRate_limit (ha : Tendsto a atTop atTop) (hc : c < 1/8) (ε : ℝ) :
    Tendsto (logRate a c ε) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/8-c))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hc)).comp tendsto_natCast_atTop_atTop
  simpa only [logRate,mul_one_div,mul_zero,add_zero] using!
    h.add ((inverse_limit ha).const_mul (137*ε))

lemma logRate_bound [NeZero n] (h : Scattering.Data κ ε)
    {t : ℝ} {p : Gas n} (hp : p ∈ ballSet h.initial κ n)
    (ha : 0 ≤ a n) (ht : t ∈ Icc (a n) (c * log (n:ℝ))) :
    wasserstein equilibrium (physical h.small t p) ≤ logRate a c ε n := by
  have he := h.pos
  apply (h.estimates hp (ha.trans ht.1)).1.trans
  refine add_le_add ?_ (div_le_div_of_nonneg_left (by positivity) (by linarith)
    (add_le_add le_rfl ht.1))
  rw [radius_exp,←exp_add,rpow_def_of_pos (size_pos n)]
  exact exp_le_exp.mpr (by linarith [ht.2])

theorem logarithmic_window (h : Scattering.Data κ ε) (hc : c < 1/8) :
    UniformWindow h.small (ballSet h.initial κ) (fun n => c * log (n:ℝ)) := by
  intro a ha _ k B L δ hδ
  filter_upwards [ha.eventually (eventually_ge_atTop 0),
    prediction_limit (logRate_limit ha hc ε) k B L hδ] with n hn hu
  intro inst p hp t ht
  exact hu _ (logRate_bound h hp hn ht)

end Gases.RingGas.Maxwell
