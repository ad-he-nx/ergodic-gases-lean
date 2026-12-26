module

public import Gases.AnalyticTime

@[expose] public section
/-! Compact bounds for the four normalized variables on [0,1]. -/
noncomputable section
namespace Gases.Approx.Limit
open Set Filter Topology Real
set_option maxHeartbeats 600000
variable {a C c ε : ℝ} {x y : ℝ}

def kBound (a C : ℝ) := (2*duration a C)^2 * exp (-2*(C-1)) * (1+8/a)
def jBound (a C : ℝ) := 1+exp (1+kBound a C)

lemma kBound_pos (ha : 0 < a) (C : ℝ) : 0 < kBound a C := by
  have := duration_pos ha C
  unfold kBound; positivity
lemma jBound_pos (a C : ℝ) : 0 < jBound a C := by unfold jBound; positivity

namespace Trial
variable (s : Trial a C c ε) (h : Parameters a c ε)
include h

lemma sizeU (hx : x ∈ I) : |s.u x| ≤ 4*duration a C := by
  obtain ⟨z,hz,_,he⟩ := s.center
  have aux {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) : s.u y - s.u x ≤ 4*duration a C := by
    obtain ⟨t,ht,eq⟩ := BG.slope hxy (fun z hz => s.mom z (Icc_subset_Icc hx.1 hy.2 hz))
    have hb := s.boundV h (Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self ht))
    rw [eq_div_iff (sub_pos.mpr hxy).ne'] at eq
    rw [← eq]
    exact (mul_le_of_le_one_right (mul_nonneg s.time.le hb.1)
      (by linarith [hx.1,hy.2] : y-x ≤ 1)).trans
      (by linarith [mul_le_mul_of_nonneg_left hb.2 s.time.le,s.time_bound h])
  rcases lt_trichotomy x z with lt|eq|gt
  · have H := s.u_inc h hx hz lt.le
    rw [abs_of_nonpos (H.trans_eq he)]
    linarith [aux hx hz lt]
  · rw [eq,he,abs_zero]; have := duration_pos h.size C; positivity
  have H := s.u_inc h hz hx gt.le
  rw [abs_of_nonneg (he.symm.trans_le H)]
  linarith [aux hz hx gt]

lemma sizeK (hx : x ∈ I) : |s.T^2 * exp (-2*s.L x) * s.R x| ≤ kBound a C := by
  rw [abs_mul,abs_of_pos (by have := s.time; positivity : 0 < s.T^2 * exp (-2*s.L x))]
  unfold kBound
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ s.time.le (s.time_bound h) 2)
    (exp_le_exp.mpr (by linarith [(s.boundsL h hx).1])) (exp_pos _).le (sq_nonneg _))
    (s.boundR h hx) (abs_nonneg _) (by positivity)

omit h in
private lemma energy_ineq {B k J D : ℝ} (hb : |k| ≤ B) :
    2*J*D + 2*D*(-(k*J)) - (1+B)*(J^2+D^2) ≤ 0 := by
  have h₁ : 2*J*D ≤ J^2+D^2 := by nlinarith [sq_nonneg (J-D)]
  have h₂ : |2*D*(-(k*J))| ≤ B*(J^2+D^2) := by
    rw [show 2*D*(-(k*J)) = (-k)*(2*J*D) by ring,abs_mul,abs_neg]
    exact mul_le_mul hb (abs_le.mpr ⟨by nlinarith [sq_nonneg (J+D)],h₁⟩)
      (abs_nonneg _) ((abs_nonneg _).trans hb)
  linarith [(abs_le.mp h₂).2]

lemma sizeField (hx : x ∈ I) : |s.J x| ≤ jBound a C ∧ |s.D x| ≤ jBound a C := by
  let k := 1+kBound a C
  let E := fun z => s.J z ^ 2 + s.D z ^ 2
  let G := fun z => E z * exp (-k*z)
  have he : G x ≤ G 0 := by
    rcases hx.1.eq_or_lt with he|hl
    · rw [he]
    have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt G
        ((2*s.J t*s.D t + 2*s.D t*(-(s.T^2*exp (-2*s.L t)*s.R t*s.J t)) -
          k*E t)*exp (-k*t)) t := by
      convert! (((s.jacobi t ht).fun_pow 2).add ((s.response t ht).fun_pow 2)).fun_mul
        (((hasDerivAt_id' t).const_mul (-k)).exp) using 1
      unfold E; norm_num; ring
    exact BG.decr hl (fun z hz => hd z ⟨hz.1,hz.2.trans hx.2⟩) (fun z hz =>
      mul_nonpos_of_nonpos_of_nonneg (energy_ineq (s.sizeK h ⟨hz.1.le,hz.2.le.trans hx.2⟩))
        (exp_pos _).le)
  have hh : E x ≤ exp k := by
    have hk : 0 < k := add_pos one_pos (kBound_pos h.size C)
    change E x * exp (-k*x) ≤ E 0*exp (-k*0) at he
    rw [show E 0 = 1 from s.normal,mul_zero,exp_zero,one_mul,neg_mul,exp_neg,← div_eq_mul_inv,
      div_le_iff₀ (exp_pos _),one_mul] at he
    exact he.trans (exp_le_exp.mpr (mul_le_of_le_one_right hk.le hx.2))
  change |s.J x| ≤ 1+exp k ∧ |s.D x| ≤ 1+exp k
  unfold E at hh
  constructor <;> nlinarith [sq_nonneg (s.J x),sq_nonneg (s.D x),sq_abs (s.J x),
    sq_abs (s.D x),exp_pos k]

end Trial

variable {η : ℕ → ℝ} (s : ∀ n : ℕ, Trial a C c (η n)) (h : ∀ n, Parameters a c (η n))
include h
lemma compactU : Bound (fun n => (s n).u) := by
  have hd := duration_pos (h 0).size C
  refine bound_of_deriv (g := fun n x => (s n).T * (s n).V x)
    ⟨4*duration a C,fun n _ hx => (s n).sizeU (h n) hx⟩
    (by positivity : 0 < 2*duration a C*2) (fun n => (s n).mom) ?_
  intro n x hx
  obtain ⟨l,r⟩ := (s n).boundV (h n) hx
  rw [abs_of_nonneg (mul_nonneg (s n).time.le l)]
  exact mul_le_mul ((s n).time_bound (h n)) r l (by positivity)

lemma compactW : Bound (fun n => (s n).w) := by
  have hd := duration_pos (h 0).size C
  have hh := hi_pos (h 0).size C
  refine bound_of_deriv (g := fun n x => (s n).T*speed a ((s n).L x)*(s n).u x)
    ⟨1,fun n _ hx => abs_le_one (h n).reach.2 ((s n).span _ hx)⟩
    (by positivity : 0 < 2*duration a C*hi a C*(4*duration a C)) (fun n => (s n).pos) ?_
  intro n x hx
  have hp := speed_pos (h n).size ((s n).L x)
  rw [abs_mul,abs_of_pos (mul_pos (s n).time hp)]
  exact mul_le_mul (mul_le_mul ((s n).time_bound (h n)) ((s n).speed_range (h n) hx).2
    hp.le (by positivity)) ((s n).sizeU (h n) hx) (abs_nonneg _) (by positivity)

lemma compactJ : Bound (fun n => (s n).J) :=
  bound_of_deriv (g := fun n => (s n).D)
    ⟨jBound a C,fun n _ hx => ((s n).sizeField (h n) hx).1⟩
    (jBound_pos a C) (fun n => (s n).jacobi) (fun n _ hx => ((s n).sizeField (h n) hx).2)

lemma compactD : Bound (fun n => (s n).D) := by
  have hk := kBound_pos (h 0).size C
  refine bound_of_deriv (g := fun n x =>
    -((s n).T^2*exp (-2*(s n).L x)*(s n).R x*(s n).J x))
    ⟨jBound a C,fun n _ hx => ((s n).sizeField (h n) hx).2⟩
    (mul_pos hk (jBound_pos a C)) (fun n => (s n).response) ?_
  intro n x hx
  rw [abs_neg,abs_mul]
  exact mul_le_mul ((s n).sizeK (h n) hx) ((s n).sizeField (h n) hx).1 (abs_nonneg _) hk.le

end Gases.Approx.Limit

