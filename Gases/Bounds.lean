module

public import Gases.Checks
public import Gases.Correctness
public import Gases.Polynomials

@[expose] public section
/-! The three inequalities on the full closed boxes in Lemma 2. -/
namespace Gases
open Set Certificate Certificate.Expr

local macro "useBox " h:ident : tactic =>
  `(tactic| (refine on_box ?_ ?_ ?_ $h ?_ ?_ ?_ <;>
    norm_num [Edge.good, Edge.lo, Edge.hi, Set.mem_Icc, Certificate.neg,
      Certificate.unit, signed, par, lo, hi, Certificate.up, top, pL, pR] <;> constructor <;> linarith))

variable {u v t x y : ℝ}

set_option maxHeartbeats 1000000 in
theorem curvature_bound (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) (ht : Param t) :
    (1+u*v)^2/100 ≤ K u v t := by
  obtain ⟨ul,ur⟩ := hu
  obtain ⟨vl,vr⟩ := hv
  obtain ⟨tl,tr⟩ := ht
  have H : 0 ≤ value u v t Kcert := by
    rcases le_total u 0 with h | h <;> rcases le_total v 0 with k | k
    · useBox checkK₁
    · rcases le_total t (-57/640) with j | j
      · rcases le_total u (-1/2) with i | i
        · useBox checkK₂
        · useBox checkK₃
      · useBox checkK₄
    · rcases le_total t (-57/640) with j | j
      · rcases le_total u (1/2) with i | i
        · useBox checkK₅
        · useBox checkK₆
      · useBox checkK₇
    · useBox checkK₈
  rw [K_residual] at H
  linarith

theorem interaction_bound (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) (ht : Param t) :
    (1-u*v)/20 ≤ B u v t := by
  obtain ⟨ul,ur⟩ := hu
  obtain ⟨vl,vr⟩ := hv
  obtain ⟨tl,tr⟩ := ht
  have H : 0 ≤ value u v t Bcert := by useBox checkB
  rw [B_residual] at H
  linarith

theorem periodic_bound (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (ht : Param t) :
    1/4 ≤ px x y t := by
  obtain ⟨xl,xr⟩ := hx
  obtain ⟨yl,yr⟩ := hy
  obtain ⟨tl,tr⟩ := ht
  have H : 0 ≤ value x y t Pcert := by useBox checkP
  rw [P_residual] at H
  linarith

lemma sq_le_one {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 1) : a^2 ≤ 1 := by
  nlinarith [ha.1,ha.2]

lemma prod_mem (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) : u*v ∈ Icc (-1:ℝ) 1 := by
  constructor <;> nlinarith [sq_le_one hu, sq_le_one hv, sq_nonneg (u+v), sq_nonneg (u-v)]

lemma diff_bound (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) :
    (u-v)^2 ≤ 2*(1-u*v) := by
  nlinarith [sq_le_one hu, sq_le_one hv]

theorem f_bounds (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) (ht : Param t) :
    4/15*(1+u*v) ≤ f u v t ∧ f u v t ≤ 4 := by
  have hh := prod_mem hu hv
  have hb : 2/3*(1+u*v) ≤ b u v := by
    unfold b; nlinarith [sq_le_one hu, sq_le_one hv]
  have h₀ : 0 ≤ b u v := by linarith [hh.1]
  have h₁ : b u v ≤ 1 + u*v := by unfold b; linarith [sq_nonneg (u+v)]
  let m := (u-v)^2 / 4 * (b u v)^2
  have hm : 0 ≤ m := by unfold m; positivity
  have hm' : m ≤ 1 := by
    calc
      m ≤ 2*(1-u*v)/4 * (1+u*v)^2 := mul_le_mul
        (by linarith [diff_bound hu hv]) (pow_le_pow_left₀ h₀ h₁ 2) (sq_nonneg _)
        (by linarith [hh.2])
      _ = (1-(u*v)^2)*((1+u*v)/2) := by ring
      _ ≤ 1*1 := mul_le_mul (by linarith [sq_nonneg (u*v)]) (by linarith [hh.2])
        (by linarith [hh.1]) zero_le_one
      _ = 1 := one_mul _
  have fe : f u v t = b u v * (1+t*m) := by unfold f m; ring
  have hlo : 2/5 ≤ 1+t*m := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) hm]
  have hhi : 1+t*m ≤ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hm]
  rw [fe]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hlo h₀]
  · nlinarith [hh.2, mul_le_mul_of_nonneg_left hhi h₀]

theorem f_pos (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) (ht : Param t)
    (hne : -1 < u*v) : 0 < f u v t := by
  linarith [(f_bounds hu hv ht).1]

end Gases
