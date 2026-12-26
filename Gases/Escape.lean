module

public import Gases.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
/-! A complete orbit confined to the closed disk must be tangent to its
boundary circle. This is the trapping alternative in Proposition 2.4 for (8). -/
noncomputable section
namespace Gases.Cap.Path
open Real Set BG
variable {q : Path} {a C : ℝ}

lemma A_le (C : ℝ) {s : ℝ} (hs : 0 ≤ s) : A C s ≤ A C 0 := by
  unfold A phi
  apply exp_le_exp.mpr
  have : 2/(1+s) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  norm_num
  linarith

lemma radial_increment (ha : 0 < a) (geo : ∀ t, q.Geodesic a C t)
    (inside : ∀ t, q.s a t ≤ 1) {u v : ℝ} (h : u < v) :
    ∃ c ∈ Ioo u v, 2 * |q.S a C c| * (v-u) ≤ a * A C 0 := by
  obtain ⟨c,hc,e⟩ := slope h (fun t _ => ds (geo t))
  have p := Apos C (q.s a c)
  have he : 2 * q.m c * (v-u) = (q.s a v - q.s a u)*a :=
    (div_eq_div_iff ha.ne' (sub_pos.mpr h).ne').mp e
  have hb : |q.s a v - q.s a u| ≤ 1 := abs_le.mpr
    ⟨by linarith [q.s_nonneg ha v,inside u], by linarith [q.s_nonneg ha u,inside v]⟩
  refine ⟨c,hc,?_⟩
  calc
    2 * |q.S a C c| * (v-u) = A C (q.s a c) * |2*q.m c*(v-u)| := by
      unfold S
      rw [abs_mul,abs_of_pos p,abs_mul,abs_mul,abs_of_pos (sub_pos.mpr h),
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      ring
    _ = |q.s a v - q.s a u| * a * A C (q.s a c) := by
      rw [he,abs_mul,abs_of_pos ha,mul_comm]
    _ ≤ 1 * a * A C 0 := mul_le_mul (mul_le_mul_of_nonneg_right hb ha.le)
      (A_le C (q.s_nonneg ha c)) p.le (by positivity)
    _ = a * A C 0 := by ring

theorem trapped (ha : 0 < a) (geo : ∀ t, q.Geodesic a C t) (inside : ∀ t, q.s a t ≤ 1) :
    ∀ t, q.s a t = 1 ∧ q.m t = 0 := by
  have mono : Monotone (q.S a C) := monotone_of_hasDerivAt_nonneg
    (fun x => dS ha (geo x)) (fun _ => sq_nonneg _)
  have H : ∀ t, q.S a C t = 0 := by
    intro t
    by_contra ht
    let r := a*A C 0 / |q.S a C t|
    have hp := mul_pos ha (Apos C 0)
    have pr := div_pos hp (abs_pos.mpr ht)
    have aux : ∀ c, |q.S a C t| ≤ |q.S a C c| → 2 * |q.S a C c| * r ≤ a * A C 0 → False := by
      intro c hc hb
      have he : |q.S a C t| * r = a*A C 0 := mul_div_cancel₀ _ (abs_pos.mpr ht).ne'
      linarith [mul_le_mul_of_nonneg_right hc pr.le]
    rcases lt_or_gt_of_ne ht with neg|pos
    · obtain ⟨c,hc,e⟩ := radial_increment ha geo inside (show t-r < t by exact sub_lt_self _ pr)
      rw [show t-(t-r) = r by ring] at e
      apply aux c _ e
      rw [abs_of_neg neg]
      exact (neg_le_neg (mono hc.2.le)).trans (neg_le_abs _)
    · obtain ⟨c,hc,e⟩ := radial_increment ha geo inside (show t < t+r by exact lt_add_of_pos_right _ pr)
      rw [show t+r-t = r by ring] at e
      apply aux c _ e
      rw [abs_of_pos pos]
      exact (mono hc.1.le).trans (le_abs_self _)
  intro t
  have hr := dS ha (geo t)
  rw [show q.S a C = fun _ => 0 from funext H] at hr
  have eq := hr.unique (hasDerivAt_const _ _)
  constructor
  · exact (inside t).eq_or_lt.resolve_right (fun h => (h_pos h (q.s_nonneg ha t)).ne' eq)
  · exact (mul_eq_zero.mp (H t)).resolve_left (Apos _ _).ne'

theorem escapes (ha : 0 < a) (geo : ∀ t, q.Geodesic a C t) (t : ℝ)
    (hin : q.s a t < 1 ∨ q.m t ≠ 0) : ∃ t, 1 < q.s a t := by
  by_contra! h
  obtain ⟨e,z⟩ := trapped ha geo h t
  exact hin.elim (fun p => p.ne e) (fun p => p z)

/-- The unit-speed boundary orbit, parametrized by angular velocity ω. -/
def circle (ρ ω : ℝ) : Path where
  x t := ρ * cos (ω*t)
  y t := ρ * sin (ω*t)
  u t := -ρ*ω * sin (ω*t)
  v t := ρ*ω * cos (ω*t)

lemma circle_s {ρ : ℝ} (hρ : 0 < ρ) (ω t : ℝ) : (circle ρ ω).s (ρ^2) t = 1 := by
  rw [s,div_eq_one_iff_eq (by positivity)]
  simp only [circle,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]

lemma circle_m (ρ ω t : ℝ) : (circle ρ ω).m t = 0 := by simp only [m,circle]; ring
lemma circle_w (ρ ω t : ℝ) : (circle ρ ω).w t = (ρ*ω)^2 := by
  simp only [w,circle,neg_mul,mul_pow,neg_sq]
  rw [← mul_add, sin_sq_add_cos_sq,mul_one]

theorem boundary_geodesic {ρ ω : ℝ} (hρ : 0 < ρ) (speed : A C 1 * (ρ*ω)^2 = 1) (t : ℝ) :
    (circle ρ ω).Geodesic (ρ^2) C t := by
  have hd := (hasDerivAt_id' t).const_mul ω
  constructor
  · convert! ((hasDerivAt_cos (ω*t)).comp t hd).const_mul ρ using 1
    simp only [circle]; ring
  · convert! ((hasDerivAt_sin (ω*t)).comp t hd).const_mul ρ using 1
    simp only [circle]; ring
  · rw [L,circle_s hρ,circle_w,circle_m]
    convert! ((hasDerivAt_sin (ω*t)).comp t hd).const_mul (-ρ*ω) using 1
    simp only [circle]
    field_simp
    ring
  · rw [L,circle_s hρ,circle_w,circle_m]
    convert! ((hasDerivAt_cos (ω*t)).comp t hd).const_mul (ρ*ω) using 1
    simp only [circle]
    field_simp
    ring
  · rw [circle_s hρ,circle_w]; exact speed

end Gases.Cap.Path
