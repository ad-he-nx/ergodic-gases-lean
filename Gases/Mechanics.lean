module

public import Gases.Models

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Hamiltonian identities in flat coordinates and the energy-angle Jacobians. -/
noncomputable section
namespace Gases.Mechanics
open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma same_level {K A : ℝ} (ha : 0 < A) : K - A = 0 ↔ K/A = 1 := by
  rw [sub_eq_zero,div_eq_one_iff_eq ha.ne']

/-- The differentials of G and H on their common level. The kinetic
energy K and the pulled back conformal factor A are functions on phase space. -/
theorem jacobi_principle {K A : E → ℝ} {x : E} (hA : ∀ y, 0 < A y)
    (dk : DifferentiableAt ℝ K x) (da : DifferentiableAt ℝ A x) (hz : K x - A x = 0) :
    fderiv ℝ (K / A) x = (A x)⁻¹ • fderiv ℝ (K - A) x := by
  have di : DifferentiableAt ℝ (K / A) x := by
    rw [div_eq_mul_inv]
    exact dk.mul ((differentiableAt_inv (hA x).ne').comp x da)
  have d := di.hasFDerivAt
  have h := (da.hasFDerivAt.mul d).sub da.hasFDerivAt
  rw [show A * (K / A) = K by
    funext y; exact mul_div_cancel₀ _ (hA y).ne',
    show (K/A) x = 1 from (same_level (hA x)).mp hz,one_smul,add_sub_cancel_right] at h
  rw [h.fderiv,inv_smul_smul₀ (hA x).ne']

def dot (p q : Plane) := p.1*q.1 + p.2*q.2

def rotate (z : Plane) : Plane := (z.1+z.2,z.1-z.2)

theorem similarity (z : Plane) : norm2 (rotate z) = 2*norm2 z := by
  simp only [rotate,norm2]; ring

theorem canonical_form (P p ds dz : Plane) :
    dot (half P + p) (ds + half dz) + dot (half P - p) (ds - half dz) =
      dot P ds + dot p dz := by
  simp only [half,dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; ring

theorem square_split (s z P p : Plane) (U : Plane → ℝ) :
    let q₁ := s + half z
    let q₂ := s - half z
    let p₁ := half P + p
    let p₂ := half P - p
    p₁ + p₂ = P ∧ half (p₁ - p₂) = p ∧ q₁-q₂ = z ∧
    (norm2 p₁ + norm2 p₂)/2 + U (q₁-q₂) = norm2 P / 4 + norm2 p + U z := by
  have e : s + half z - (s-half z) = z := by ext <;> simp [half]
  dsimp only
  rw [e]
  refine ⟨?_,?_,rfl,?_⟩
  · ext <;> simp [half]
  · ext <;> simp [half]
  · simp only [norm2,half,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]; ring

theorem momentum_energy (p₁ p₂ : Plane) (U : ℝ) :
    (norm2 p₁ + norm2 p₂)/2 + U = norm2 (p₁+p₂)/4 ↔ norm2 (half (p₁-p₂)) + U = 0 := by
  simp only [norm2,half,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  constructor <;> intro h <;> linarith

def rG (c A G : ℝ) := √(G*A/c)

lemma polar_sq (r θ : ℝ) : norm2 (polar r θ) = r^2 := by
  simp only [polar,norm2,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]

theorem accessible {c A : ℝ} (hc : 0 < c) (ha : 0 < A) (θ : ℝ) :
    0 < rH c A 0 ∧ c * norm2 (polar (rH c A 0) θ) - A = 0 := by
  rw [polar_sq,rH,zero_add]
  exact ⟨sqrt_pos.mpr (div_pos ha hc),by rw [sq_sqrt (div_pos ha hc).le,
    mul_div_cancel₀ _ hc.ne',sub_self]⟩

/-- Jacobian in momentum space for the variables energy and angle. -/
def jac (r : ℝ → ℝ) (e θ : ℝ) :=
  deriv (fun h => (polar (r h) θ).1) e * deriv (fun t => (polar (r e) t).2) θ -
  deriv (fun h => (polar (r h) θ).2) e * deriv (fun t => (polar (r e) t).1) θ

lemma polar_jac {r : ℝ → ℝ} {e d : ℝ} (hr : HasDerivAt r d e) (θ : ℝ) :
    jac r e θ = d * r e := by
  unfold jac polar
  rw [(hr.mul_const (cos θ)).deriv, (hr.mul_const (sin θ)).deriv,
      ((hasDerivAt_sin θ).const_mul (r e)).deriv, ((hasDerivAt_cos θ).const_mul (r e)).deriv]
  linear_combination d * r e * cos_sq_add_sin_sq θ

theorem density_ratio {c A : ℝ} (hc : 0 < c) (ha : 0 < A) (θ : ℝ) :
    rH c A 0 = rG c A 1 ∧ jac (rH c A) 0 θ = 1/(2*c) ∧
    jac (rG c A) 1 θ = A * jac (rH c A) 0 θ := by
  have eH : 0 < (0+A)/c := by rw [zero_add]; positivity
  have eG : 0 < 1*A/c := by positivity
  have hH := (((hasDerivAt_id' (0:ℝ)).add_const A).div_const c).sqrt eH.ne'
  have hG := (((hasDerivAt_id' (1:ℝ)).mul_const A).div_const c).sqrt eG.ne'
  rw [polar_jac (r := rH c A) hH,polar_jac (r := rG c A) hG]
  unfold rH rG
  rw [zero_add,one_mul]
  have := sqrt_pos.mpr (div_pos ha hc)
  constructor
  · rfl
  constructor <;> field_simp

end Gases.Mechanics
