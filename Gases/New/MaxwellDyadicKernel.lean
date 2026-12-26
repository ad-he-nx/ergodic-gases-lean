module

public import Gases.New.MaxwellLongResult

@[expose] public section
/-! Compactly supported symmetric integer noise. A positive linear
functional is convenient because only finitely many lattice indices
can contribute. Every kernel below is built by binary averaging. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

def step (h : ℝ) (i : ℤ) := (i:ℝ)*h

lemma step_add (h : ℝ) (i j : ℤ) : step h (i+j) = step h i + step h j := by
  simp [step,add_mul]

lemma step_neg (h : ℝ) (i : ℤ) : step h (-i) = -step h i := by simp [step]
lemma step_zero (h : ℝ) : step h 0 = 0 := by simp [step]

structure Kernel (h : ℝ) where
  avg : (ℤ → ℝ) →ₗ[ℝ] ℝ
  radius : ℝ
  positive : ∀ f, (∀ i, |step h i| ≤ radius → 0 ≤ f i) → 0 ≤ avg f
  unit : avg (fun _ => 1) = 1
  even : ∀ f, avg (fun i => f (-i)) = avg f

variable {h : ℝ}

namespace Kernel

variable (K : Kernel h)
def energy := K.avg fun i => (step h i)^2
def mode (t : ℝ) := K.avg fun i => cos (t*step h i)

lemma const (c : ℝ) : K.avg (fun _ => c) = c := by
  have he : (fun _ : ℤ => c) = c • (fun _ => (1:ℝ)) := by ext; simp
  rw [he,map_smul,K.unit,smul_eq_mul,mul_one]

lemma mono {f g : ℤ → ℝ} (he : ∀ i, |step h i| ≤ K.radius → f i ≤ g i) :
    K.avg f ≤ K.avg g := by
  rw [←sub_nonneg,←map_sub]
  exact K.positive _ (fun i hi => sub_nonneg.mpr (he i hi))

lemma congr {f g : ℤ → ℝ} (he : ∀ i, |step h i| ≤ K.radius → f i = g i) :
    K.avg f = K.avg g :=
  le_antisymm (K.mono fun i hi => (he i hi).le) (K.mono fun i hi => (he i hi).ge)

lemma abs_le {f g : ℤ → ℝ} (he : ∀ i, |step h i| ≤ K.radius → |f i| ≤ g i) :
    |K.avg f| ≤ K.avg g := by
  rw [_root_.abs_le]
  constructor
  · rw [← map_neg]
    exact K.mono fun i hi => (_root_.abs_le.mp (he i hi)).1
  · exact K.mono fun i hi => (_root_.abs_le.mp (he i hi)).2

lemma bound {f : ℤ → ℝ} {C : ℝ} (he : ∀ i, |step h i| ≤ K.radius → |f i| ≤ C) :
    |K.avg f| ≤ C :=
  (K.abs_le (g := fun _ => C) he).trans_eq (K.const C)

lemma mode_le (t : ℝ) : |K.mode t| ≤ 1 := K.bound fun _ _ => abs_cos_le_one _

def atomic (h : ℝ) : Kernel h where
  avg := LinearMap.proj 0
  radius := 0
  positive f hf := hf 0 (by rw [step_zero,abs_zero])
  unit := rfl
  even f := by change f (-0) = _;rw [neg_zero];rfl

def split (d : ℤ) : Kernel h where
  avg :=
    { toFun := fun f => K.avg fun i => (f (i+d) + f (i+ -d))/2
      map_add' := by
        intro f g
        rw [←map_add]
        congr 1
        ext
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c f
        rw [RingHom.id_apply,←map_smul]
        congr 1
        ext
        simp only [Pi.smul_apply,smul_eq_mul]
        ring }
  radius := K.radius + |step h d|
  positive := by
    intro f hf
    apply K.positive
    intro i hi
    have hh (j : ℤ) (hj : |step h j| = |step h d|) : 0 ≤ f (i+j) := by
      apply hf
      rw [step_add]
      exact (abs_add_le _ _).trans (add_le_add hi hj.le)
    exact div_nonneg (add_nonneg (hh d rfl) (hh (-d) (by rw [step_neg,abs_neg]))) (by norm_num)
  unit := by
    change K.avg (fun _ => (1+1)/2) = 1
    rw [K.const];norm_num
  even := by
    intro f
    change K.avg (fun i => (f (-(i+d))+f (-(i+ -d)))/2) = _
    rw [← K.even]
    simp only [neg_add,neg_neg]
    exact congrArg K.avg (funext fun i => by rw [add_comm (f (i+ -d))])

lemma split_energy (d : ℤ) :
    (K.split d).energy = K.energy + (step h d)^2 := by
  have he (i : ℤ) : ((step h (i+d))^2 + (step h (i+ -d))^2)/2 =
      (step h i)^2 + (step h d)^2 := by rw [step_add,step_add,step_neg];ring
  change K.avg (fun i => ((step h (i+d))^2 + (step h (i+ -d))^2)/2) = _
  simp_rw [he]
  exact (map_add K.avg (fun i => (step h i)^2) (fun _ => (step h d)^2)).trans
    (congrArg (K.energy + ·) (K.const _))

lemma split_mode (d : ℤ) (t : ℝ) :
    (K.split d).mode t = K.mode t * cos (t*step h d) := by
  have he (i : ℤ) : (cos (t*step h (i+d)) + cos (t*step h (i+ -d)))/2 =
      cos (t*step h d) * cos (t*step h i) := by
    rw [step_add,step_add,step_neg,mul_add,mul_add,mul_neg,cos_add,cos_add,cos_neg,sin_neg]
    ring
  change K.avg (fun i => (cos (t*step h (i+d)) + cos (t*step h (i+ -d)))/2) = _
  simp_rw [he]
  rw [mul_comm (K.mode t)]
  exact map_smul K.avg (cos (t*step h d)) (fun i => cos (t*step h i))

end Kernel
end Gases.RingGas.Maxwell.Dyadic
