module

public import PairSums.MassJacobi

@[expose] public section
/-! Equivalence with the Euclidean plane perpendicular to the vector
of square roots of the three masses. In particular every orthonormal
coordinate system in that plane induces a Frame in physical coordinates. -/
noncomputable section
namespace PairSums
open Real
open scoped ContDiff


variable {m₁ m₂ m₃ : ℝ} {B : Plane →ₗ[ℝ] Triple}

def spaceDot (x y : Triple) : ℝ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def massNormal (m₁ m₂ m₃ : ℝ) : Triple := (√m₁,√m₂,√m₃)

def diagonal (a b c : ℝ) : Triple →ₗ[ℝ] Triple where
  toFun x := (a*x.1,b*x.2.1,c*x.2.2)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' t x := by ext <;> simp <;> ring

def weight (m₁ m₂ m₃ : ℝ) := diagonal (√m₁) (√m₂) (√m₃)
def unweight (m₁ m₂ m₃ : ℝ) := diagonal (√m₁)⁻¹ (√m₂)⁻¹ (√m₃)⁻¹

structure WeightedFrame (m₁ m₂ m₃ : ℝ) (B : Plane →ₗ[ℝ] Triple) : Prop where
  orthogonal : ∀ X, spaceDot (massNormal m₁ m₂ m₃) (B X) = 0
  isometric : ∀ X Y, spaceDot (B X) (B Y) = dot X Y

section
variable (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
include h₁ h₂ h₃

lemma weight_unweight (x : Triple) :
    weight m₁ m₂ m₃ (unweight m₁ m₂ m₃ x) = x := by
  ext <;> simp [weight,unweight,diagonal,
    (Real.sqrt_pos.mpr h₁).ne',(Real.sqrt_pos.mpr h₂).ne',(Real.sqrt_pos.mpr h₃).ne']

lemma unweight_weight (x : Triple) :
    unweight m₁ m₂ m₃ (weight m₁ m₂ m₃ x) = x := by
  ext <;> simp [weight,unweight,diagonal,
    (Real.sqrt_pos.mpr h₁).ne',(Real.sqrt_pos.mpr h₂).ne',(Real.sqrt_pos.mpr h₃).ne']

lemma weight_center (x : Triple) :
    spaceDot (massNormal m₁ m₂ m₃) (weight m₁ m₂ m₃ x) = center m₁ m₂ m₃ x := by
  change √m₁ * (√m₁*x.1) + √m₂ * (√m₂*x.2.1) + √m₃ * (√m₃*x.2.2) = _
  rw [←mul_assoc,←mul_assoc,←mul_assoc,
    Real.mul_self_sqrt h₁.le,Real.mul_self_sqrt h₂.le,Real.mul_self_sqrt h₃.le]
  rfl

lemma weight_metric (x y : Triple) :
    spaceDot (weight m₁ m₂ m₃ x) (weight m₁ m₂ m₃ y) = massDot m₁ m₂ m₃ x y := by
  have he {m : ℝ} (hm : 0 < m) (x y : ℝ) : √m*x*(√m*y) = m*x*y := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt hm.le,mul_assoc]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (he h₁ x.1 y.1) (he h₂ x.2.1 y.2.1)) (he h₃ x.2.2 y.2.2)

theorem Frame.weighted (hB : Frame m₁ m₂ m₃ B) :
    WeightedFrame m₁ m₂ m₃ ((weight m₁ m₂ m₃).comp B) := by
  constructor
  · intro X
    exact (weight_center h₁ h₂ h₃ (B X)).trans (hB.zeroCenter X)
  intro X Y
  exact (weight_metric h₁ h₂ h₃ (B X) (B Y)).trans (hB.isometric X Y)

theorem WeightedFrame.physical (hB : WeightedFrame m₁ m₂ m₃ B) :
    Frame m₁ m₂ m₃ ((unweight m₁ m₂ m₃).comp B) := by
  constructor
  · intro X
    rw [←weight_center h₁ h₂ h₃,LinearMap.comp_apply,weight_unweight h₁ h₂ h₃]
    exact hB.orthogonal X
  intro X Y
  rw [←weight_metric h₁ h₂ h₃,LinearMap.comp_apply,LinearMap.comp_apply,
    weight_unweight h₁ h₂ h₃,weight_unweight h₁ h₂ h₃]
  exact hB.isometric X Y

theorem WeightedFrame.parametrizes (hB : WeightedFrame m₁ m₂ m₃ B) (x : Triple) :
    spaceDot (massNormal m₁ m₂ m₃) x = 0 ↔ ∃! X, B X = x := by
  let U := unweight m₁ m₂ m₃
  have hi : Function.Injective U :=
    Function.LeftInverse.injective (g := weight m₁ m₂ m₃) (weight_unweight h₁ h₂ h₃)
  have he := (hB.physical h₁ h₂ h₃).parametrizes h₁ h₂ h₃ (U x)
  rw [← weight_center h₁ h₂ h₃,show weight m₁ m₂ m₃ (U x) = x from weight_unweight h₁ h₂ h₃ x] at he
  simpa only [LinearMap.comp_apply,← show U = unweight m₁ m₂ m₃ from rfl,hi.eq_iff] using! he

end
end PairSums
