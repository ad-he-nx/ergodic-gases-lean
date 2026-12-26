module

public import Gases.New.ScatterPrepared

@[expose] public section
/-! Position modes tested after undoing an arbitrary amount of free
streaming. Normalizing the test by its Lipschitz constant measures
the surviving information in the position–velocity distribution. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric Scattering
open scoped ENNReal NNReal Topology

variable {n : ℕ} {k θ d : ℝ} {μ : Measure Particle}

def drift (k θ d : ℝ) (p : Particle) := wave k θ (shear d p).1

lemma drift_integrable [IsFiniteMeasure μ] : Integrable (drift k θ d) μ :=
  (integrable_const 1).mono'
    ((wave_meas _ _).comp (shear_cont d).fst.measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

lemma drift_zero (hk : k=1 ∨ k=2) : ∫ p, drift k θ d p ∂equilibrium = 0 := by
  have he := integral_map (f := fun p : Particle => wave k θ p.1) (shear_law d).aemeasurable
    ((wave_meas _ _).comp measurable_fst).aestronglyMeasurable
  rw [(shear_law d).map_eq] at he
  unfold drift
  rw [←he,equilibrium,integral_prod_symm _ (wave_int _ _)]
  simp [wave_mean hk]

lemma drift_lip (hk : k=1 ∨ k=2) (θ d : ℝ) (x y : Particle) :
    |drift k θ d x - drift k θ d y| ≤ |k| * (1+|d|)*cost x y := by
  obtain ⟨r,hr,hd⟩ := optimal_difference x.1 y.1
  have h₁ : (shear d x).1 = ((arg y.1+r+d*x.2:ℝ):Angle) := by
    simp only [shear,AddCircle.coe_add,arg_coe,hr,add_sub_cancel]
  have h₂ : (shear d y).1 = ((arg y.1+d*y.2:ℝ):Angle) := by
    simp only [shear,AddCircle.coe_add,arg_coe]
  rw [drift,drift,h₁,h₂,wave_eval _ _ _ hk,wave_eval _ _ _ hk]
  apply (abs_cos_sub_cos_le _ _).trans
  rw [add_sub_add_right_eq_sub,←mul_sub,abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show arg y.1+r+d*x.2-(arg y.1+d*y.2)= r + d*(x.2-y.2) by ring]
  apply (abs_add_le _ _).trans
  rw [hd,abs_mul,cost,Real.dist_eq]
  nlinarith [dist_nonneg (x:=x.1) (y:=y.1),abs_nonneg (x.2-y.2),
    mul_nonneg (abs_nonneg d) (dist_nonneg (x:=x.1) (y:=y.1))]

def driftProbe (k θ d : ℝ) (p : Particle) := drift k θ d p / (|k| * (1+|d|))

lemma driftProbe_lip (hk : k=1 ∨ k=2) (θ d : ℝ) (x y : Particle) :
    |driftProbe k θ d x - driftProbe k θ d y| ≤ cost x y := by
  have hp : 0 < |k| * (1+|d|) := by rcases hk with rfl|rfl <;> positivity
  rw [driftProbe,driftProbe,←sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm (cost x y)]
  exact drift_lip hk θ d x y

lemma driftProbe_integrable [IsFiniteMeasure μ] :
    Integrable (driftProbe k θ d) μ := drift_integrable.div_const _

lemma driftProbe_mean (hk : k=1 ∨ k=2) :
    ∫ p, driftProbe k θ d p ∂equilibrium = 0 := by
  simp only [driftProbe,integral_div,drift_zero hk,zero_div]

lemma driftProbe_test (x : State n) (hk : k=1 ∨ k=2) (θ d : ℝ) :
    empirical (driftProbe k θ d) (cover x) = mode (free x d).1 k θ / (|k| * (1+|d|)) := by
  have h (i : Fin n) : drift k θ d (label (cover x) i) = cos (k*(free x d).1 i + θ) := by
    change wave k θ ((x.1 i:Angle)+((d*x.2 i:ℝ):Angle)) = _
    rw [←AddCircle.coe_add,wave_eval _ _ _ hk]
    rfl
  simp only [empirical,avg,driftProbe,h,←Finset.sum_div,mode]
  ring

lemma drift_bound [NeZero n] (x : State n) (hk : k=1 ∨ k=2) (θ d : ℝ) :
    |mode (free x d).1 k θ| ≤ |k| * (1+|d|)*wasserstein equilibrium (cover x) := by
  have hh := empirical_bound equilibrium_moment (cover x) driftProbe_integrable
    (driftProbe_lip hk θ d)
  have hp : 0 < |k| * (1+|d|) := by rcases hk with rfl|rfl <;> positivity
  rwa [driftProbe_mean hk,sub_zero,driftProbe_test _ hk,abs_div,abs_of_pos hp,
    div_le_iff₀ hp,mul_comm (wasserstein _ _)] at hh

end Gases.RingGas.Maxwell
