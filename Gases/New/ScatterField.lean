module

public import Gases.New.ScatterTail
public import Gases.New.RingTransport
public import Gases.New.MaxwellLaw

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

def kern (κ : ℝ) (x : Angle) := K κ (arg x)

lemma kern_eq (κ x : ℝ) : kern κ x = K κ x := K_eq_of_wrap (arg_coe _)

lemma kern_diff (κ : ℝ) (x y : Angle) : kern κ (x-y) = K κ (arg x-arg y) :=
  K_eq_of_wrap (by rw [arg_coe,AddCircle.coe_sub,arg_coe,arg_coe])

lemma kern_lip (κ : ℝ) (x y : Angle) :
    |kern κ x - kern κ y| ≤ 5*|κ| * dist x y := by
  obtain ⟨r,hr,hd⟩ := optimal_difference x y
  have he : kern κ x = K κ (r + arg y) :=
    K_eq_of_wrap (by rw [arg_coe,AddCircle.coe_add,hr,arg_coe,sub_add_cancel])
  rw [he,←hd]
  simpa only [add_sub_cancel_right] using! force_lip κ (r+arg y) (arg y)

lemma kern_cont (κ : ℝ) : Continuous (kern κ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨5*|κ|,by positivity⟩) fun x y => by
    rw [Real.dist_eq]; exact kern_lip κ x y).continuous

lemma dist_sub_bound (x y z w : Angle) :
    dist (x-y) (z-w) ≤ dist x z + dist y w := by
  simpa only [dist_sub_right,dist_sub_left] using! dist_triangle (x-y) (z-y) (z-w)

lemma kern_i [IsFiniteMeasure μ] {X : Particle → Angle} (hc : Continuous X) (κ : ℝ) :
    Integrable (fun y => kern κ (X y)) μ :=
  (integrable_const (3*|κ|)).mono' ((kern_cont _).comp hc).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact force_bound _ _)

lemma abs_avg_le [IsProbabilityMeasure μ] {f : Particle → ℝ} {a : ℝ}
    (h : ∀ p, |f p| ≤ a) : |∫ p, f p ∂μ| ≤ a := by
  simpa using! (norm_integral_le_of_norm_le (f:=f) (μ:=μ) (integrable_const a)
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact h p))

def field (μ : Measure Particle) (κ : ℝ) (X : Particle → Angle) (x : Angle) :=
  ∫ y, kern κ (x-X y) ∂μ

lemma field_cont [IsFiniteMeasure μ] {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]
    {X : Z → Particle → Angle} {x : Z → Angle} (κ : ℝ)
    (hc : ∀ z, Continuous (X z)) (ht : ∀ p, Continuous (fun z => X z p))
    (hx : Continuous x) : Continuous fun z => field μ κ (X z) (x z) := by
  exact continuous_of_dominated (F := fun z p => kern κ (x z - X z p))
    (fun z => (kern_i (continuous_const.sub (hc z)) κ).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact force_bound _ _)
    (integrable_const (3*|κ|)) (ae_of_all _ fun p => (kern_cont κ).comp (hx.sub (ht p)))

lemma field_lip [IsProbabilityMeasure μ] {X Y : Particle → Angle} {x y : Angle}
    (κ : ℝ) (hc : Continuous X) (hd : Continuous Y)
    (h : ∀ p, dist (X p) (Y p) ≤ r) (h' : dist x y ≤ r) :
    |field μ κ X x - field μ κ Y y| ≤ 10*|κ| * r := by
  unfold field
  rw [←integral_sub (kern_i (X := fun p => x - X p) (continuous_const.sub hc) κ) (kern_i (X := fun p => y - Y p) (continuous_const.sub hd) κ)]
  apply abs_avg_le
  intro p
  apply (kern_lip κ _ _).trans
  have hh := (dist_sub_bound x (X p) y (Y p)).trans (add_le_add h' (h p))
  apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ 5*|κ| by positivity)).trans
  exact le_of_eq (by ring)
end Gases.RingGas.Scattering

