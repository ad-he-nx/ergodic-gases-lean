module

public import Gases.New.MaxwellApprox

@[expose] public section
/-! An explicit cost estimate for any target
probability on the cylinder with finite first moment. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Approximation
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology
variable (μ : Measure Particle) [IsProbabilityMeasure μ]
local notation "samples" => Measure.infinitePi (fun _ : ℕ => μ)
variable (hμ : FirstMoment μ)
variable {n : ℕ} [NeZero n] {F : Grid} {p : Gas n} {β D : ℝ}

lemma matched_mass (hp : Fits μ F p β) (hb : 0 ≤ β) (i : Fin n) :
    β ≤ ((allocate μ hp hb).row i).real (cell F (F (label p i))) := by
  let y := F (label p i)
  have hy : y ∈ F.range := F.mem_range_self _
  have he : β ≤ portion μ F p β i y := by
    have H := portion_ge μ hp i hy
    simpa [y,flag_self] using! H
  have hh : ENNReal.ofReal β ≤ (allocate μ hp hb).row i (cell F y) := by
    change _ ≤ mixture μ F p β i _
    rw [mixture,Measure.finsetSum_apply]
    apply (ENNReal.ofReal_le_ofReal he).trans
    rw [←segment_cell μ hp hb i hy (Subset.rfl : cell F y ⊆ cell F y)]
    exact Finset.single_le_sum (f := fun z => segment μ F p β i z (cell F y))
      (fun _ _ => zero_le) hy
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hh

lemma mismatch_mass (hp : Fits μ F p β) (hb : 0 ≤ β) (i : Fin n) :
    ((allocate μ hp hb).row i).real (cell F (F (label p i)))ᶜ ≤ 1 - β := by
  rw [measureReal_compl (cell_meas _ _),probReal_univ]
  exact sub_le_sub_left (matched_mass μ hp hb i) _

include hμ
lemma row_bound (hp : Fits μ F p β) (hb : 0 ≤ β) (hd : 0 ≤ D)
    (hD : ∀ x y, cost (F x) (F y) ≤ D) (hi : Integrable (distort F) μ)
    (i : Fin n) :
    (∫ y, cost (label p i) y ∂(allocate μ hp hb).row i) ≤
      distort F (label p i) + (1-β)*D + ∫ y, distort F y ∂(allocate μ hp hb).row i := by
  let P := allocate μ hp hb
  let x := label p i
  have hm := (cell_meas F (F x)).compl
  have hc : Integrable (fun _ => distort F x) (P.row i) := integrable_const _
  have hf : Integrable ((cell F (F x))ᶜ.indicator (fun _ => D)) (P.row i) :=
    (integrable_const D).indicator hm
  have hg := P.integrable hi i
  have h := integral_mono (P.integrable (cost_integrable hμ x) i)
    ((hc.add hf).add hg) (split_cost hD x)
  rw [integral_add' (hc.add hf) hg,integral_add' hc hf,integral_indicator_const D hm,
    integral_const,probReal_univ,one_smul,smul_eq_mul] at h
  exact h.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mismatch_mass μ hp hb i) hd)) le_rfl)

theorem coupling_bound (hp : Fits μ F p β) (hb : 0 ≤ β) (hd : 0 ≤ D)
    (hD : ∀ x y, cost (F x) (F y) ≤ D) (hi : Integrable (distort F) μ) :
    wasserstein μ p ≤ empirical (distort F) p + (1-β)*D +
      ∫ y, distort F y ∂μ := by
  apply (wasserstein_le (allocate μ hp hb) p).trans
  rw [Transport.price,avg,div_le_iff₀ (size_pos n)]
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => row_bound μ hμ hp hb hd hD hi i).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,(allocate μ hp hb).integral hi]
  have he : n*empirical (distort F) p = ∑ i, distort F (label p i) := avg_spec _
  rw [←he]
  exact le_of_eq (by ring)

lemma approx_integrable (k : ℕ) : Integrable (distort (approx k)) μ :=
  ((cost_integrable hμ 0).const_mul 2).mono'
    (distort_meas _).aestronglyMeasurable (ae_of_all _ (approx_bound k))

lemma approx_limit : Tendsto (fun k => ∫ x, distort (approx k) x ∂μ) atTop (𝓝 0) := by
  have H (x : Particle) : Tendsto (fun k => distort (approx k) x) atTop (𝓝 0) := by
    have hl : Tendsto (fun k => approx k x) atTop (𝓝 x) :=
      SimpleFunc.tendsto_approxOn measurable_id (mem_univ (0 : Particle))
        (x := x) (subset_closure (mem_univ _))
    have hc : Continuous (fun y => cost y x) := by unfold cost; fun_prop
    have h := (hc.tendsto x).comp hl
    simpa only [Function.comp_def,distort, cost,dist_self,add_zero] using! h
  have h := tendsto_integral_of_dominated_convergence (fun x => 2 * cost 0 x)
    (F := fun k => distort (approx k)) (f := fun _ => 0)
    (fun _ => (distort_meas _).aestronglyMeasurable)
    ((cost_integrable hμ 0).const_mul 2)
    (fun k => ae_of_all _ (approx_bound k)) (ae_of_all _ H)
  simpa only [integral_zero] using! h

lemma eventual_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂samples, ∀ᶠ n in atTop, wasserstein μ (draw n ω) < ε := by
  obtain ⟨k,hk⟩ := ((approx_limit μ hμ).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))).exists
  let F := approx k
  obtain ⟨D,hD,hd⟩ := grid_diameter F
  let β := max 0 (1-ε/4/D)
  have hb : 0 ≤ β := le_max_left _ _
  have hb' : β < 1 := max_lt zero_lt_one (by
    linarith [show 0 < ε/4/D by positivity])
  have he : (1-β)*D ≤ ε/4 := (le_div_iff₀ hD).mp
    (by linarith [show 1-ε/4/D ≤ β from le_max_right _ _])
  filter_upwards [eventually_fits μ F hb',empirical_lln μ (distort_meas F) (approx_integrable μ hμ k)]
    with ω hω hll
  have hav : (∫ x, distort F x ∂μ) < ε/4 := hk
  have hu : ∀ᶠ n in atTop, empirical (distort F) (draw n ω) < ε/2 :=
    hll.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hω,hu,eventually_ge_atTop 1] with n hn hn' hn₀
  haveI : NeZero n := ⟨by omega⟩
  apply (coupling_bound μ hμ hn hb hD.le hd (approx_integrable μ hμ k)).trans_lt
  change empirical (distort F) _ + _ + (∫ y, distort F y ∂μ) < _
  linarith


end Gases.RingGas.Maxwell.Approximation
