module

public import Gases.DropsNull
public import Gases.NullJacobian

@[expose] public section
/-! A rank-two differential into the three lifted coordinates has a
nonsingular two-coordinate projection. This suffices even when no
single projection works throughout the domain. -/
noncomputable section
namespace Gases.NullProjection
open MeasureTheory Function Set Real Metric Filter Topology Surface

def xy : State →L[ℝ] Plane := ContinuousLinearMap.fst ℝ Plane ℝ
def xz : State →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp xy).prod (ContinuousLinearMap.snd ℝ Plane ℝ)
def yz : State →L[ℝ] Plane :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp xy).prod (ContinuousLinearMap.snd ℝ Plane ℝ)

lemma columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Plane →L[ℝ] E) (p : Plane) :
    M p = p.1 • M (1,0) + p.2 • M (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

lemma minor_ne {M : Plane →L[ℝ] Plane} {u v : Plane}
    (hu : M (1,0) = u) (hv : M (0,1) = v)
    (h : u.1*v.2 - u.2*v.1 ≠ 0) : Injective M := by
  intro p q he
  let z := p - q
  have E : M z = 0 := by rw [show z = p-q from rfl,map_sub,he,sub_self]
  rw [columns M z,hu,hv] at E
  have hx : z.1 * u.1 + z.2 * v.1 = 0 := congrArg Prod.fst E
  have hy : z.1 * u.2 + z.2 * v.2 = 0 := congrArg Prod.snd E
  apply sub_eq_zero.mp
  change z = 0
  apply Prod.ext
  · change z.1 = 0
    apply mul_right_cancel₀ h
    linear_combination v.2 * hx - v.1 * hy
  · change z.2 = 0
    apply mul_right_cancel₀ h
    linear_combination u.1 * hy - u.2 * hx

lemma rank_two {M : Plane →L[ℝ] State} (h : Injective M) :
    Injective (xy.comp M) ∨ Injective (xz.comp M) ∨ Injective (yz.comp M) := by
  let u := M (1,0)
  let v := M (0,1)
  by_cases a : u.1.1 * v.1.2 - u.1.2 * v.1.1 = 0
  swap
  · exact Or.inl (minor_ne (u := u.1) (v := v.1) rfl rfl a)
  by_cases b : u.1.1 * v.2 - u.2 * v.1.1 = 0
  swap
  · exact Or.inr (Or.inl (minor_ne (u := (u.1.1,u.2)) (v := (v.1.1,v.2)) rfl rfl b))
  by_cases c : u.1.2 * v.2 - u.2 * v.1.2 = 0
  swap
  · exact Or.inr (Or.inr (minor_ne (u := (u.1.2,u.2)) (v := (v.1.2,v.2)) rfl rfl c))
  have zero (s t : ℝ) (H : s • u - t • v = 0) : s = 0 := by
    have H' : M (s,-t) = M 0 := by rw [columns,map_zero,neg_smul,← sub_eq_add_neg]; exact H
    exact congrArg Prod.fst (h H')
  have hx : v.1.1 = 0 := by
    apply zero v.1.1 u.1.1
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Prod.fst_zero,Prod.snd_zero] <;> linarith
  have hy : v.1.2 = 0 := by
    apply zero v.1.2 u.1.2
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Prod.fst_zero,Prod.snd_zero] <;> linarith
  have hz : v.2 = 0 := by
    apply zero v.2 u.2
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Prod.fst_zero,Prod.snd_zero] <;> linarith
  have H : M (0,1) = M 0 := by rw [map_zero]; exact Prod.ext (Prod.ext hx hy) hz
  exact False.elim (one_ne_zero (congrArg Prod.snd (h H)))

lemma null_projected {s : Set Plane} {f : Plane → State}
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (J : State →L[ℝ] Plane) (hJ : volume (J '' (f '' s)) = 0) :
    volume {x ∈ s | Injective (J.comp (fderiv ℝ f x))} = 0 := by
  refine null_source (f := J ∘ f) ?_ ?_
  · intro x hx
    refine ⟨J.differentiableAt.comp x (hd x hx.1),?_⟩
    rw [fderiv_comp _ J.differentiableAt (hd x hx.1),J.fderiv]
    exact hx.2
  · rw [image_comp]
    exact measure_mono_null (image_mono (image_mono (sep_subset s _))) hJ

theorem null_domain {s : Set Plane} {f : Plane → State}
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hi : ∀ x ∈ s, Injective (fderiv ℝ f x)) (h : DropsNull (f '' s)) :
    volume s = 0 := by
  refine measure_mono_null ?_
    (measure_union_null (null_projected hd xy h.1)
      (measure_union_null (null_projected hd xz h.2.1) (null_projected hd yz h.2.2)))
  intro x hx
  rcases rank_two (hi x hx) with a|b|c
  · exact Or.inl ⟨hx,a⟩
  · exact Or.inr (Or.inl ⟨hx,b⟩)
  · exact Or.inr (Or.inr ⟨hx,c⟩)

end Gases.NullProjection
