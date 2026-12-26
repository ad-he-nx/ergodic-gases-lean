module

public import Gases.AnalyticKernel

@[expose] public section
/-! Elementary concentration estimates for the normalized power kernels.
These estimates apply uniformly on the full universal cover. -/
noncomputable section
namespace Gases.Approx.Trig
open Real Set Filter Topology Pole Surface MeasureTheory Metric
set_option maxHeartbeats 600000
variable {F : Point → ℝ} {a b δ ε : ℝ}

lemma gap (hd : 0 < δ) :
    ∃ a ∈ Ico (0:ℝ) 4, ∀ q ∈ box, δ ≤ ‖q‖ → K q ≤ a := by
  let c := min δ (π/2)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ π := (min_le_right _ _).trans (by linarith [pi_pos])
  have hs := cos_lt_cos_of_nonneg_of_le_pi le_rfl hc' hc
  rw [cos_zero] at hs
  refine ⟨3+cos c,⟨by linarith [neg_one_le_cos c],by linarith⟩,?_⟩
  have bound (z : ℝ) (hz : z ∈ Icc (-π) π) (hz' : δ ≤ |z|) : cos z ≤ cos c := by
    have H := cos_le_cos_of_nonneg_of_le_pi hc.le (abs_le.mpr hz) ((min_le_left _ _).trans hz')
    rwa [cos_abs] at H
  intro q hq hq'
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,le_max_iff] at hq'
  unfold K
  rcases hq' with h|h
  · linarith [bound _ hq.1 h,cos_le_one q.2]
  linarith [bound _ hq.2 h,cos_le_one q.1]

lemma mass_lower (hb : b ∈ Ioo (0:ℝ) 4) :
    ∃ C > (0:ℝ), ∀ n : ℕ, C*b^n ≤ mass n := by
  have h : b < K 0 := by simpa [K] using! (show b < 2+1+1 by linarith [hb.2])
  obtain ⟨d,hd,hδ⟩ := Metric.mem_nhds_iff.mp
    (K_cont.continuousAt.eventually (lt_mem_nhds h))
  let r := min (d/2) π
  have hr : 0 < r := by unfold r; positivity
  let S := closedBall (0 : Point) r
  have compactS : IsCompact S := isCompact_closedBall _ _
  have sub : S ⊆ box := by
    intro q hq
    rw [box_iff]
    exact (by simpa [S,mem_closedBall] using! hq : ‖q‖ ≤ r).trans (min_le_right _ _)
  have hS : 0 < volume.real S := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0:Point) hr).ne' compactS.measure_lt_top.ne
  refine ⟨volume.real S,hS,?_⟩
  intro n
  have hi : IntegrableOn (fun p => K p^n) box := int (K_cont.pow n)
  have hC : IntegrableOn (fun _ : Point => b^n) S :=
    continuousOn_const.integrableOn_compact compactS
  have lo : (∫ _ : Point in S, b^n) ≤ ∫ p in S, K p^n := by
    apply setIntegral_mono_on hC (hi.mono_set sub) compactS.measurableSet
    intro p hp
    have he : p ∈ ball (0:Point) d := (mem_closedBall.mp hp).trans_lt
      ((min_le_left _ _).trans_lt (by linarith))
    exact pow_le_pow_left₀ hb.1.le (le_of_lt (hδ he)) n
  rw [setIntegral_const,smul_eq_mul] at lo
  exact lo.trans (setIntegral_mono_set hi
    (Eventually.of_forall (fun p => pow_nonneg (K_nn p) n)) (Eventually.of_forall sub))

lemma mass_pos (n : ℕ) : 0 < mass n := by
  obtain ⟨C,hC,H⟩ := mass_lower (show (1:ℝ) ∈ Ioo 0 4 by norm_num)
  exact lt_of_lt_of_le (by positivity) (H n)

lemma tail (ha : a ∈ Ico (0:ℝ) 4) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, D*a^n < ε*mass n := by
  obtain ⟨b,hb,hb'⟩ := exists_between ha.2
  have bp := ha.1.trans_lt hb
  obtain ⟨C,hc,H⟩ := mass_lower ⟨bp,hb'⟩
  have hn := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha.1 bp.le)
    ((div_lt_one bp).mpr hb)
  have hd : Tendsto (fun n : ℕ => D*(a/b)^n) atTop (𝓝 0) := by
    simpa using! hn.const_mul D
  filter_upwards [hd.eventually (gt_mem_nhds (mul_pos he hc))] with n hn
  change D * (a/b)^n < ε*C at hn
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),mul_assoc] at hn
  exact hn.trans_le (mul_le_mul_of_nonneg_left (H n) he.le)

private lemma estimate (hf : Continuous F) {D : ℝ} (hd : 0 < D) (bound : ∀ p, |F p| ≤ D)
    (approx : ∀ p q : Point, ‖q‖ < δ → |F (p+q)-F p| < ε)
    (he : 0 < ε) (ha : 0 ≤ a) (away : ∀ q ∈ box, δ ≤ ‖q‖ → K q ≤ a)
    (p : Point) (n : ℕ) :
    |(∫ q in box, K q^n * F (p+q)) - mass n * F p| ≤
      mass n * ε + volume.real box * (a^n * (2*D)) := by
  have ht : IntegrableOn (fun q => K q^n * F (p+q)) box := int (by unfold K; fun_prop)
  have ht' : IntegrableOn (fun q => K q^n * F p) box := int (by unfold K; fun_prop)
  have hi : IntegrableOn (fun q => K q^n * ε) box := int (by unfold K; fun_prop)
  have hc : IntegrableOn (fun _ : Point => a^n * (2*D)) box := int continuous_const
  have hq : (∫ q in box, ‖K q^n * F (p+q) - K q^n * F p‖) ≤
      ∫ q in box, K q^n * ε + a^n * (2*D) := by
    apply setIntegral_mono_on (ht.sub ht').norm (hi.add hc) measurable
    intro q hq
    have hk := K_nn q
    change ‖K q^n * F (p+q) - K q^n * F p‖ ≤ K q^n * ε + a^n * (2*D)
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hk n)]
    rcases lt_or_ge ‖q‖ δ with small|large
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (approx p q small).le (by positivity)) (by positivity)
    have hg : |F (p+q) - F p| ≤ 2*D := by
      linarith [abs_sub (F (p+q)) (F p),bound (p+q),bound p]
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hk (away q hq large) n) hg (abs_nonneg _) (by positivity))
  rw [integral_add hi hc,integral_mul_const,setIntegral_const,smul_eq_mul] at hq
  unfold mass
  rw [← integral_mul_const,← integral_sub ht ht',← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans hq

theorem uniform_average (hf : Continuous F) (h : torus F) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p, |average F n p - F p| < ε := by
  obtain ⟨D,hd,bound⟩ := h.bound hf
  have he' : 0 < ε/2 := by positivity
  obtain ⟨δ,hδ,approx⟩ := h.uniform hf he'
  obtain ⟨a,ha,away⟩ := gap hδ
  filter_upwards [tail ha (volume.real box * (2*D)) he'] with n hn
  intro p
  have hm := mass_pos n
  rw [average,div_sub' hm.ne',abs_div,abs_of_pos hm,div_lt_iff₀ hm]
  linarith only [hn,estimate hf hd bound approx he' ha.1 away p n]

end Gases.Approx.Trig

