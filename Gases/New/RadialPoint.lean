module

public import Gases.New.RadialAnnulus

@[expose] public section
/-! Continuity allows us to freeze a test on the inner sphere, since
its oscillation on each short ray in the annulus tends uniformly to zero. -/
noncomputable section
namespace Gases.RingGas.Radial
open Set Real Filter Topology MeasureTheory Metric
open scoped ENNReal

variable {n : ℕ} {a δ : ℝ} {f : Hyper n → ℝ}

lemma oscillation (hf : Continuous f) (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ v ∈ ann n a δ, ‖f v - f (radial a v)‖ ≤ ε := by
  have hc := (isCompact_closedBall (0 : Hyper n) (√a+1)).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨η,hη,close⟩ := Metric.uniformContinuousOn_iff.mp hc ε he
  have ht : Tendsto (fun s : ℝ => √(a+2*s)) (𝓝[>] 0) (𝓝 √a) := by
    have H : Continuous (fun s : ℝ => √(a+2*s)) := by fun_prop
    simpa using! (H.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right (√a)
    (lt_min zero_lt_one hη)))] with δ hδ v hv
  obtain ⟨hl,hu⟩ := mem_ann.mp hv
  have dist : dist v (radial a v) < η := by
    rw [radial_dist ha hl]
    linarith [min_le_right (1:ℝ) η]
  have hvb : v ∈ closedBall 0 (√a+1) := by
    rw [mem_closedBall,dist_zero_right]; linarith [min_le_left (1:ℝ) η]
  have hrb : radial a v ∈ closedBall 0 (√a+1) :=
    closedBall_subset_closedBall (by linarith) (radial_mem a v)
  rw [← dist_eq_norm]
  exact (close _ hvb _ hrb dist).le

lemma int_ann (hf : Continuous f) (a δ : ℝ) : IntegrableOn f (ann n a δ) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 √(a+2*δ))).mono_set
    (diff_subset.trans ball_subset_closedBall)

def average (f : Hyper n → ℝ) (a δ : ℝ) := (∫ v in ann n a δ, f v) / δ

lemma average_bound {B : ℝ} (hd : 0 < δ) (hf : ∀ v ∈ ann n a δ, ‖f v‖ ≤ B) :
    ‖average f a δ‖ ≤ B * (volume.real (ann n a δ) / δ) := by
  rw [average,norm_div,Real.norm_of_nonneg hd.le,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (norm_setIntegral_le_of_norm_le_const (ann_finite n a δ) hf) hd.le

variable [NeZero n] [Nontrivial (Hyper n)]

lemma volume_limit (n : ℕ) [NeZero n] [Nontrivial (Hyper n)] (ha : 0 < a) :
    Tendsto (fun δ => volume.real (ann n a δ) / δ)
      (𝓝[>] (0:ℝ)) (𝓝 (slopeR n a * unitVol n)) := by
  refine ((dq_limit n ha).mul_const (unitVol n)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hd using (volume_ann ha hd).symm

lemma error_limit (hf : Continuous f) (ha : 0 < a) :
    Tendsto (average (fun v => f v - f (radial a v)) a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let C := |slopeR n a * unitVol n| + 1
  have hc : 0 < C := by unfold C; positivity
  have hl : slopeR n a * unitVol n < C :=
    lt_of_le_of_lt (le_abs_self _) (lt_add_of_pos_right _ zero_lt_one)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [self_mem_nhdsWithin,oscillation hf ha (div_pos he hc),
    (volume_limit n ha).eventually (gt_mem_nhds hl)] with δ hd he' hu
  rw [dist_zero_right]
  exact (average_bound hd he').trans_lt
    ((mul_lt_mul_of_pos_left hu (div_pos he hc)).trans_eq (div_mul_cancel₀ _ hc.ne'))

theorem average_limit (hf : Continuous f) (ha : 0 < a) :
    Tendsto (average f a) (𝓝[>] (0:ℝ))
      (𝓝 (slopeR n a * (unitVol n * ∫ v, f (radial a v) ∂diskLaw n))) := by
  let C := unitVol n * ∫ v, f (radial a v) ∂diskLaw n
  have h := (error_limit hf ha).add ((dq_limit n ha).mul_const C)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hd
  rw [show dq n a δ * C = _ from (frozen_ann hf ha hd).symm,average,average,
    integral_sub (int_ann hf a δ) (frozen_int a hf _ (ann_finite n a δ))]
  ring

end Gases.RingGas.Radial
