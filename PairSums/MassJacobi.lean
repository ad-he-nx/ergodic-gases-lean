module

public import PairSums.MassBase

@[expose] public section
/-! Orthonormal bases of the zero-center plane, including explicit
Jacobi coordinates for arbitrary positive masses. -/
noncomputable section
namespace PairSums
open Real
open scoped ContDiff


variable {m₁ m₂ m₃ a b : ℝ} {e f : Triple}

def chart (e f : Triple) : Plane →ₗ[ℝ] Triple where
  toFun p := p.1 • e + p.2 • f
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' c p := by simp [smul_add,mul_smul]

theorem chart_frame (he : center m₁ m₂ m₃ e = 0) (hf : center m₁ m₂ m₃ f = 0)
    (hee : massDot m₁ m₂ m₃ e e = 1) (hff : massDot m₁ m₂ m₃ f f = 1)
    (hef : massDot m₁ m₂ m₃ e f = 0) : Frame m₁ m₂ m₃ (chart e f) := by
  constructor
  · intro p
    change center m₁ m₂ m₃ (p.1 • e + p.2 • f) = 0
    simp only [center,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    linear_combination p.1*he + p.2*hf
  · intro p q
    change massDot m₁ m₂ m₃ (p.1 • e + p.2 • f) (q.1 • e + q.2 • f) = dot p q
    simp only [massDot,dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at *
    linear_combination (p.1*q.1)*hee + (p.2*q.2)*hff + (p.1*q.2+p.2*q.1)*hef

def unit (a : ℝ) (e : Triple) := (√a)⁻¹ • e

lemma center_unit (a : ℝ) (he : center m₁ m₂ m₃ e = 0) :
    center m₁ m₂ m₃ (unit a e) = 0 := by
  simp only [center,unit,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linear_combination (√a)⁻¹*he

lemma dot_unit (a b : ℝ) :
    massDot m₁ m₂ m₃ (unit a e) (unit b f) =
      (√a)⁻¹ * (√b)⁻¹ * massDot m₁ m₂ m₃ e f := by
  simp only [massDot,unit,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma unit_self (ha : 0 < a) (he : massDot m₁ m₂ m₃ e e = a) :
    massDot m₁ m₂ m₃ (unit a e) (unit a e) = 1 := by
  rw [dot_unit,he,←sq,inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']

def jacobi (m₁ m₂ m₃ : ℝ) : Plane →ₗ[ℝ] Triple :=
  chart (unit (1/m₁ + 1/m₂) (1/m₁,-(1/m₂),0))
    (unit (1/(m₁+m₂) + 1/m₃) (1/(m₁+m₂),1/(m₁+m₂),-(1/m₃)))

theorem jacobi_frame (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    Frame m₁ m₂ m₃ (jacobi m₁ m₂ m₃) := by
  apply chart_frame
  · apply center_unit
    simp [center,mul_neg,h₁.ne',h₂.ne']
  · apply center_unit
    simp only [center]
    field_simp
    ring
  · apply unit_self (by positivity)
    simp [massDot,mul_neg,h₁.ne',h₂.ne']
  · apply unit_self (by positivity)
    simp only [massDot]
    field_simp
  rw [dot_unit]
  simp [massDot,mul_neg,h₁.ne',h₂.ne']

end PairSums
