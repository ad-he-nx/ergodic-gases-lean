module

public import Gases.New.ScatterGood

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

/-- A gas, discrete or continuous, labelled by a common probability space. -/
structure Solution (ν : Measure (Ticket n)) (κ : ℝ) where
  x : ℝ → Ticket n → Angle
  v : ℝ → Ticket n → ℝ
  cx : Continuous (Function.uncurry x)
  cv : Continuous (Function.uncurry v)
  lift : ℝ → Ticket n → ℝ
  coe : ∀ t z, (lift t z : Angle) = x t z
  dx : ∀ t z, HasDerivAt (fun s => lift s z) (v t z) t
  dv : ∀ t z, HasDerivAt (fun s => v s z)
    (∫ y, kern κ (x t z - x t y) ∂ν) t
  major : ∀ T, ∃ f, Integrable f ν ∧ ∀ t, |t| ≤ T → ∀ z, |v t z| ≤ f z

namespace Solution
variable {ν : Measure (Ticket n)} [IsProbabilityMeasure ν] (A B : Solution ν κ)

def acc (t : ℝ) (z : Ticket n) := ∫ y, kern κ (A.x t z - A.x t y) ∂ν

lemma xi (t : ℝ) (z : Ticket n) :
    Integrable (fun y => kern κ (A.x t z - A.x t y)) ν := by
  have hc : Continuous (A.x t) := A.cx.comp (continuous_const.prodMk continuous_id)
  exact (integrable_const (3*|κ|)).mono'
    ((kern_cont _).comp (continuous_const.sub hc)).aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact force_bound _ _)

lemma ca : Continuous (Function.uncurry A.acc) := by
  refine continuous_of_dominated (F := fun (u : ℝ × Ticket n) y => kern κ (A.x u.1 u.2 - A.x u.1 y))
    (fun z => (A.xi z.1 z.2).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact force_bound _ _)
    (integrable_const (3*|κ|)) (ae_of_all _ fun y => ?_)
  exact (kern_cont _).comp (A.cx.sub (A.cx.comp (continuous_fst.prodMk continuous_const)))

lemma acc_bound (t : ℝ) (z : Ticket n) : |A.acc t z| ≤ 3*|κ| := by
  have h := norm_integral_le_of_norm_le
    (f := fun y => kern κ (A.x t z - A.x t y)) (μ := ν) (integrable_const (3*|κ|))
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact force_bound _ _)
  simpa [acc] using! h

def dxErr (t : ℝ) (z : Ticket n) := dist (A.x t z) (B.x t z)
def dvErr (t : ℝ) (z : Ticket n) := |A.v t z - B.v t z|
def daErr (t : ℝ) (z : Ticket n) := |A.acc t z - B.acc t z|

lemma goodX : Good ν (A.dxErr B) :=
  Good.of_bound (A.cx.dist B.cx) (fun _ _ => dist_nonneg)
    (fun _ => ⟨_,integrable_const π,fun _ _ _ => angle_bound _ _⟩)

omit [IsProbabilityMeasure ν] in
lemma goodV : Good ν (A.dvErr B) := by
  refine Good.of_bound (A.cv.sub B.cv).abs (fun _ _ => abs_nonneg _) (fun T => ?_)
  obtain ⟨f,hi,hf⟩ := A.major T
  obtain ⟨g,hj,hg⟩ := B.major T
  exact ⟨_,hi.add hj,fun t ht z => (abs_sub _ _).trans (add_le_add (hf t ht z) (hg t ht z))⟩

lemma goodA : Good ν (A.daErr B) :=
  Good.of_bound (A.ca.sub B.ca).abs (fun _ _ => abs_nonneg _)
    (fun _ => ⟨_,integrable_const (3*|κ| + 3*|κ|),fun t _ z =>
      (abs_sub _ _).trans (add_le_add (A.acc_bound t z) (B.acc_bound t z))⟩)

end Solution
end Gases.RingGas.Scattering

