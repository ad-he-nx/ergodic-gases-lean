module

public import Gases.New.MaxwellInput

@[expose] public section
/-! The correction implementing both exact constraints tends to zero
in the coupling that keeps labels fixed. The formula with total division
is defined also on the zero-variance exceptional set. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology
variable {n : ℕ} {κ : ℝ}

def spread (g : Vec n) := second g - avg g ^ 2
def ratio (κ : ℝ) (p : Gas n) := √(available κ (lift p.1)) / √(spread p.2)
def corrected (κ : ℝ) (p : Gas n) : Gas n :=
  (p.1,fun i => ratio κ p * (p.2 i - avg p.2))
def margin (κ : ℝ) (p : Gas n) :=
  |ratio κ p - 1| * (spread p.2 + 1) + |avg p.2|

lemma corrected_meas (κ : ℝ) : Measurable (corrected (n := n) κ) := by
  have hc : Continuous (spread (n := n)) := second_cont.sub (avg_cont.pow 2)
  have ha : Measurable (ratio (n := n) κ) :=
    ((available_cont κ).measurable.comp (lift_meas.comp measurable_fst)).sqrt.div
      (hc.measurable.comp measurable_snd).sqrt
  exact measurable_fst.prodMk (Measurable.of_eval fun i =>
    ha.mul (((measurable_pi_apply i).comp measurable_snd).sub (avg_cont.measurable.comp measurable_snd)))

lemma corrected_eq [NeZero n] (κ : ℝ) : corrected (n := n) κ = project κ := by
  funext p
  refine Prod.ext rfl ?_
  funext i
  have he : ‖center p.2‖ = √(n*spread p.2) := by
    rw [spread,←center_sq,sqrt_sq (norm_nonneg _)]
  simp only [corrected,project,sample,projectV,ratio,center_apply,he,
    Real.sqrt_mul (Nat.cast_nonneg n)]
  have hn := Real.sqrt_pos.mpr (size_pos n)
  rw [← mul_div_assoc,
    show √(n:ℝ) * √(available κ (lift p.1)) * (p.2 i-avg p.2) =
      √(n:ℝ) * (√(available κ (lift p.1)) * (p.2 i-avg p.2)) by ring,
    mul_div_mul_left _ _ hn.ne']
  ring

lemma corrected_law [NeZero n] (κ : ℝ) :
    MeasurePreserving (corrected (n := n) κ) (tilted κ n) (shellLaw κ n) := by
  rw [corrected_eq]
  exact project_law κ

lemma spread_sum [NeZero n] (g : Vec n) :
    ∑ i, (g i-avg g)^2 = n*spread g := by
  rw [spread,←center_sq,hyper_sq]
  rfl

lemma point_error (u v c : ℝ) :
    |c*(u-v)-u| ≤ |c-1| *((u-v)^2+1)+|v| := by
  have h : |u-v| ≤ (u-v)^2 + 1 := by
    nlinarith [sq_abs (u-v),sq_nonneg (|u-v|-1)]
  rw [show c*(u-v)-u = (c-1)*(u-v)-v by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _)) le_rfl

lemma gap_corrected [NeZero n] (κ : ℝ) (p : Gas n) :
    gap (corrected κ p) p ≤ margin κ p := by
  rw [gap,avg,div_le_iff₀ (size_pos n)]
  have h (i : Fin n) : cost (label (corrected κ p) i) (label p i) ≤
      |ratio κ p - 1| *((p.2 i - avg p.2)^2+1)+|avg p.2| := by
    simp only [cost,label,corrected,dist_self,zero_add,Real.dist_eq]
    exact point_error _ _ _
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,spread_sum,
    Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  unfold margin
  exact le_of_eq (by ring)

lemma lln_spread : ∀ᵐ ω ∂series,
    Tendsto (fun n => spread (draw n ω).2) atTop (𝓝 1) := by
  filter_upwards [lln_avg,lln_second] with ω hm hs
  simpa only [spread,zero_pow (by decide : 2 ≠ 0),sub_zero] using! hs.sub (hm.pow 2)

lemma lln_ratio (κ : ℝ) : ∀ᵐ ω ∂series,
    Tendsto (fun n => ratio κ (draw n ω)) atTop (𝓝 1) := by
  filter_upwards [lln_available κ,lln_spread] with ω ha hs
  simpa only [ratio,sqrt_one,div_one] using! ha.sqrt.div hs.sqrt (by simp)

lemma lln_margin (κ : ℝ) : ∀ᵐ ω ∂series,
    Tendsto (fun n => margin κ (draw n ω)) atTop (𝓝 0) := by
  filter_upwards [lln_ratio κ,lln_spread,lln_avg] with ω hr hs hm
  simpa only [margin,sub_self,abs_zero,zero_mul,add_zero] using!
    (((hr.sub_const 1).abs).mul (hs.add_const 1)).add hm.abs

theorem corrected_lln (κ : ℝ) : ∀ᵐ ω ∂series,
    Tendsto (fun n => wasserstein equilibrium (corrected κ (draw n ω))) atTop (𝓝 0) := by
  filter_upwards [lln_transport,lln_margin κ] with ω hw hm
  have hu := hm.add hw
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => wasserstein_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  haveI : NeZero n := ⟨by omega⟩
  exact (wasserstein_tri equilibrium_moment _ (draw n ω)).trans
    (add_le_add (gap_corrected _ _) le_rfl)

end Gases.RingGas.Maxwell
