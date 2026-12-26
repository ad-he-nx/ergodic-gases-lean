module

public import Gases.New.MaxwellTransport
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

@[expose] public section
/-! Finite approximations of the one-particle space. Quantization error
tends to zero in mean. Each cell has the correct limiting sample frequency,
including empty cells and nonempty cells of zero probability. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology
variable {n : ℕ}

abbrev Grid := SimpleFunc Particle Particle
def distort (F : Grid) (x : Particle) : ℝ := cost (F x) x
lemma distort_meas (F : Grid) : Measurable (distort F) :=
  ((F.measurable.fst).dist measurable_fst).add ((F.measurable.snd).dist measurable_snd)

lemma cost_dist (x y : Particle) : cost x y ≤ 2*dist x y := by
  rw [cost,Prod.dist_eq,two_mul (max _ _)]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)
lemma dist_cost (x y : Particle) : dist x y ≤ cost x y := by
  rw [cost,Prod.dist_eq]
  exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

def approx (k : ℕ) : Grid :=
  SimpleFunc.approxOn id measurable_id univ 0 (mem_univ _) k

lemma approx_bound (k : ℕ) (x : Particle) : ‖distort (approx k) x‖ ≤ 2 * cost 0 x := by
  rw [distort,Real.norm_of_nonneg (cost_nonneg _ _)]
  have he : edist (approx k x) x ≤ edist (0 : Particle) x :=
    SimpleFunc.edist_approxOn_le measurable_id (mem_univ (0 : Particle)) x k
  rw [edist_dist,edist_dist,ENNReal.ofReal_le_ofReal_iff dist_nonneg] at he
  exact (cost_dist _ _).trans (mul_le_mul_of_nonneg_left (he.trans (dist_cost _ _)) (by norm_num))

lemma approx_integrable (k : ℕ) : Integrable (distort (approx k)) equilibrium :=
  ((cost_integrable equilibrium_moment 0).const_mul 2).mono'
    (distort_meas _).aestronglyMeasurable (ae_of_all _ (approx_bound k))

lemma approx_limit : Tendsto (fun k => ∫ x, distort (approx k) x ∂equilibrium) atTop (𝓝 0) := by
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
    ((cost_integrable equilibrium_moment 0).const_mul 2)
    (fun k => ae_of_all _ (approx_bound k)) (ae_of_all _ H)
  simpa only [integral_zero] using! h

lemma grid_diameter (F : Grid) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y, cost (F x) (F y) ≤ D := by
  have he := (F.finite_range.prod F.finite_range).image (fun z => cost z.1 z.2)
  obtain ⟨B,hB⟩ := he.bddAbove
  exact ⟨max 1 B,lt_of_lt_of_le one_pos (le_max_left _ _),
    fun x y => le_trans (hB ⟨(F x,F y),⟨⟨x,rfl⟩,⟨y,rfl⟩⟩,rfl⟩) (le_max_right _ _)⟩

def cell (F : Grid) (y : Particle) := F ⁻¹' ({y} : Set Particle)
def flag (F : Grid) (y : Particle) := (cell F y).indicator (1 : Particle → ℝ)
def mass (F : Grid) (y : Particle) := equilibrium.real (cell F y)
def count (F : Grid) (p : Gas n) (y : Particle) := empirical (flag F y) p

lemma cell_meas (F : Grid) (y : Particle) : MeasurableSet (cell F y) := F.measurableSet_fiber y
lemma mass_nn (F : Grid) (y : Particle) : 0 ≤ mass F y := ENNReal.toReal_nonneg
lemma flag_nn (F : Grid) (y x : Particle) : 0 ≤ flag F y x :=
  indicator_nonneg (fun _ _ => one_pos.le) _
lemma flag_self (F : Grid) (x : Particle) : flag F (F x) x = 1 :=
  indicator_of_mem (show x ∈ cell F (F x) from rfl) _

lemma flag_sum (F : Grid) (x : Particle) : ∑ y ∈ F.range, flag F y x = 1 := by
  rw [Finset.sum_eq_single_of_mem (F x) (F.mem_range_self x),flag_self]
  intro y _ h
  exact indicator_of_notMem (show x ∉ cell F y from Ne.symm h) _

lemma cell_split (F : Grid) :
    ∑ y ∈ F.range, equilibrium.restrict (cell F y) = equilibrium := by
  ext s hs
  rw [Measure.finsetSum_apply]
  have h := F.sum_range_measure_preimage_singleton (equilibrium.restrict s)
  simp_rw [Measure.restrict_apply' hs,inter_comm _ s] at h
  simp only [Measure.restrict_apply hs,cell]
  simpa only [inter_univ] using! h

lemma mass_sum (F : Grid) : ∑ y ∈ F.range, mass F y = 1 := by
  unfold mass
  simp only [Measure.real_def]
  rw [←ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  unfold cell
  rw [F.sum_range_measure_preimage_singleton,measure_univ,ENNReal.toReal_one]

lemma count_nn (F : Grid) (p : Gas n) (y : Particle) : 0 ≤ count F p y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _ _ _) (Nat.cast_nonneg _)

lemma count_sum [NeZero n] (F : Grid) (p : Gas n) :
    ∑ y ∈ F.range, count F p y = 1 := by
  simp only [count,empirical,avg,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [flag_sum,(size_pos n).ne']

lemma count_lln (F : Grid) (y : Particle) :
    ∀ᵐ ω ∂series, Tendsto (fun n => count F (draw n ω) y) atTop (𝓝 (mass F y)) := by
  have h := empirical_lln (measurable_one.indicator (cell_meas F y))
    ((integrable_const (1:ℝ)).indicator (cell_meas F y))
  rw [integral_indicator_one (cell_meas F y)] at h
  exact h

lemma count_null (F : Grid) (y : Particle) (h : mass F y = 0) :
    ∀ᵐ ω ∂series, ∀ n, count F (draw n ω) y = 0 := by
  have hz : equilibrium (cell F y) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  have he : ∀ᵐ ω ∂series, ∀ i, ω i ∉ cell F y := by
    apply ae_all_iff.mpr
    intro i
    have h0 : ∀ᵐ x ∂equilibrium, x ∉ cell F y := by
      rw [ae_iff]
      simpa using! hz
    exact (draw_eval i).quasiMeasurePreserving.ae h0
  filter_upwards [he] with ω hω
  intro n
  have H (i : Fin n) : flag F y (label (draw n ω) i) = 0 :=
    indicator_of_notMem (hω i) _
  simp [count,empirical,avg,H]

end Gases.RingGas.Maxwell
