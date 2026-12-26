module

public import Gases.New.MaxwellAllocation

@[expose] public section
/-! A deterministic coupling estimate. The three errors are the two
quantization errors and the cost of transporting the common residual
mixture between representatives of the finitely many cells. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology
variable {n : ℕ} [NeZero n] {F : Grid} {p : Gas n} {β D : ℝ}

lemma matched_mass (hp : Fits F p β) (hb : 0 ≤ β) (i : Fin n) :
    β ≤ ((allocate hp hb).row i).real (cell F (F (label p i))) := by
  let y := F (label p i)
  have hy : y ∈ F.range := F.mem_range_self _
  have he : β ≤ portion F p β i y := by
    have H := portion_ge hp i hy
    simpa [y,flag_self] using! H
  have hh : ENNReal.ofReal β ≤ (allocate hp hb).row i (cell F y) := by
    change _ ≤ mixture F p β i _
    rw [mixture,Measure.finsetSum_apply]
    apply (ENNReal.ofReal_le_ofReal he).trans
    rw [←segment_cell hp hb i hy (Subset.rfl : cell F y ⊆ cell F y)]
    exact Finset.single_le_sum (f := fun z => segment F p β i z (cell F y))
      (fun _ _ => zero_le) hy
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hh

lemma mismatch_mass (hp : Fits F p β) (hb : 0 ≤ β) (i : Fin n) :
    ((allocate hp hb).row i).real (cell F (F (label p i)))ᶜ ≤ 1 - β := by
  rw [measureReal_compl (cell_meas _ _),probReal_univ]
  exact sub_le_sub_left (matched_mass hp hb i) _

omit [NeZero n] in
lemma split_cost (hD : ∀ x y, cost (F x) (F y) ≤ D) (x y : Particle) :
    cost x y ≤ distort F x + (cell F (F x))ᶜ.indicator (fun _ => D) y + distort F y := by
  have h : cost (F x) (F y) ≤ (cell F (F x))ᶜ.indicator (fun _ => D) y := by
    by_cases hy : y ∈ cell F (F x)
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hy),show F y = F x from hy]
      simp [cost]
    rw [indicator_of_mem hy]
    exact hD x y
  unfold distort
  rw [cost_comm (F x) x]
  linarith [cost_tri x (F x) y,cost_tri (F x) (F y) y]

lemma row_bound (hp : Fits F p β) (hb : 0 ≤ β) (hd : 0 ≤ D)
    (hD : ∀ x y, cost (F x) (F y) ≤ D) (hi : Integrable (distort F) equilibrium)
    (i : Fin n) :
    (∫ y, cost (label p i) y ∂(allocate hp hb).row i) ≤
      distort F (label p i) + (1-β)*D + ∫ y, distort F y ∂(allocate hp hb).row i := by
  let P := allocate hp hb
  let x := label p i
  have hm := (cell_meas F (F x)).compl
  have hc : Integrable (fun _ => distort F x) (P.row i) := integrable_const _
  have hf : Integrable ((cell F (F x))ᶜ.indicator (fun _ => D)) (P.row i) :=
    (integrable_const D).indicator hm
  have hg := P.integrable hi i
  have h := integral_mono (P.integrable (cost_integrable equilibrium_moment x) i)
    ((hc.add hf).add hg) (split_cost hD x)
  rw [integral_add' (hc.add hf) hg,integral_add' hc hf,integral_indicator_const D hm,
    integral_const,probReal_univ,one_smul,smul_eq_mul] at h
  exact h.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mismatch_mass hp hb i) hd)) le_rfl)

theorem coupling_bound (hp : Fits F p β) (hb : 0 ≤ β) (hd : 0 ≤ D)
    (hD : ∀ x y, cost (F x) (F y) ≤ D) (hi : Integrable (distort F) equilibrium) :
    wasserstein equilibrium p ≤ empirical (distort F) p + (1-β)*D +
      ∫ y, distort F y ∂equilibrium := by
  apply (wasserstein_le (allocate hp hb) p).trans
  rw [Transport.price,avg,div_le_iff₀ (size_pos n)]
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => row_bound hp hb hd hD hi i).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,(allocate hp hb).integral hi]
  have he : n*empirical (distort F) p = ∑ i, distort F (label p i) := avg_spec _
  rw [←he]
  exact le_of_eq (by ring)

end Gases.RingGas.Maxwell
