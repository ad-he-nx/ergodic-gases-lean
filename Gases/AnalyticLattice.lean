module

public import Gases.AnalyticCore
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section
/-! All lifts of the two pole centers, indexed without multiplicity. Normalizing
the squared distance by a fixed quadratic in the center makes its reciprocal,
off the circles, a single analytic map to a Banach algebra. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface BoundedContinuousFunction
set_option maxHeartbeats 600000
abbrev Index := ℤ × ℤ
def cx (j : Index) : ℝ := (1 + (j.1:ℝ) + (j.2:ℝ))*π
def cy (j : Index) : ℝ := ((j.1:ℝ) - (j.2:ℝ))*π
def r (j : Index) (p : Point) := (p.1-cx j)^2+(p.2-cy j)^2
def scale (j : Index) := 2+cx j^2+cy j^2

lemma r_nn (j : Index) (p : Point) : 0 ≤ r j p := by unfold r; positivity
lemma scale_pos (j : Index) : 0 < scale j := by unfold scale; positivity
lemma scale_lower (j : Index) : 1 + (j.1:ℝ)^2 + (j.2:ℝ)^2 ≤ scale j := by
  have hp : (1:ℝ) ≤ π := by linarith [sin_le pi_div_two_pos.le,sin_pi_div_two,pi_pos]
  have h : (1+(j.1:ℝ)+(j.2:ℝ))^2 + ((j.1:ℝ)-(j.2:ℝ))^2 ≤
      cx j^2+cy j^2 := by
    unfold cx cy; rw [mul_pow,mul_pow,← add_mul]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp)
  unfold scale
  linarith [sq_nonneg (1+(j.1:ℝ)),sq_nonneg (1+(j.2:ℝ))]

private lemma base_sum : Summable (fun n : ℤ => 1 / (1 + (n:ℝ)^2)) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity) _
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).add
      (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable)
  intro n
  rcases eq_or_ne n 0 with h|h
  · simp [h]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [h,↓reduceIte,add_zero]
  exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hn) (le_add_of_nonneg_left zero_le_one)

theorem weight_sum : Summable (fun j : Index => 1 / scale j ^ 4) := by
  have h : 0 ≤ (fun n : ℤ => 1 / (1 + (n:ℝ)^2)) := fun n => by
    change 0 ≤ 1 / (1 + (n:ℝ)^2); positivity
  apply Summable.of_nonneg_of_le (fun j => by have := scale_pos j; positivity) _
    (base_sum.mul_of_nonneg base_sum h h)
  intro j
  rw [div_mul_div_comm,one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  have hs := scale_lower j
  have h₁ : 1 + (j.1:ℝ)^2 ≤ scale j := by linarith [sq_nonneg (j.2:ℝ)]
  have h₂ : 1 + (j.2:ℝ)^2 ≤ scale j := by linarith [sq_nonneg (j.1:ℝ)]
  have hp := scale_pos j
  have hq : 1 ≤ scale j := by linarith [sq_nonneg (j.2:ℝ)]
  calc
    _ ≤ scale j * scale j := mul_le_mul h₁ h₂ (by positivity) hp.le
    _ = scale j ^ 2 := (sq _).symm
    _ ≤ scale j ^ 4 := pow_le_pow_right₀ hq (by decide)

variable {s : Set Index} {a : ℝ} {p : Point}

abbrev Seq (s : Set Index) := s →ᵇ ℝ

def wt (s : Set Index) : Seq s := ofNormedAddCommGroupDiscrete (fun j => 1 / scale j) 1 (by
  intro j
  have hs := scale_pos j
  rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by unfold scale; linarith [sq_nonneg (cx j),sq_nonneg (cy j)]) |>.trans_eq (by norm_num))

def wx (s : Set Index) : Seq s := ofNormedAddCommGroupDiscrete (fun j => cx j / scale j) 1 (by
  intro j
  have hs := scale_pos j
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hs,div_le_one hs]
  unfold scale
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (cx j+1),sq_nonneg (cy j)],
    by nlinarith [sq_nonneg (cx j-1),sq_nonneg (cy j)]⟩)

def wy (s : Set Index) : Seq s := ofNormedAddCommGroupDiscrete (fun j => cy j / scale j) 1 (by
  intro j
  have hs := scale_pos j
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hs,div_le_one hs]
  unfold scale
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (cy j+1),sq_nonneg (cx j)],
    by nlinarith [sq_nonneg (cy j-1),sq_nonneg (cx j)]⟩)

def poly (s : Set Index) (a : ℝ) (p : Point) : Seq s :=
  1 + (p.1^2+p.2^2-a-2) • wt s - (2*p.1) • wx s - (2*p.2) • wy s

lemma poly_at (s : Set Index) (a : ℝ) (p : Point) (j : s) :
    poly s a p j = (r j p - a) / scale j := by
  change 1 + (p.1^2+p.2^2-a-2) * (1/scale j) -
    2*p.1*(cx j/scale j) - 2*p.2*(cy j/scale j) = _
  have hs := scale_pos j
  field_simp
  unfold scale r; ring

attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

lemma poly_analytic (s : Set Index) (a : ℝ) (p : Point) : AnalyticAt ℝ (poly s a) p := by
  unfold poly; fun_prop

lemma poly_unit (h : ∀ j ∈ s, r j p ≠ a) : IsUnit (poly s a p) := by
  have nz (j : s) : poly s a p j ≠ 0 := by
    rw [poly_at]
    exact div_ne_zero (sub_ne_zero.mpr (h j j.property)) (scale_pos j).ne'
  let C := 2+2*p.1^2+2*p.2^2+2*|a|
  have hc : 0 < C := by unfold C; positivity
  have hh : ∀ᶠ j : s in cofinite, ‖(poly s a p j)⁻¹‖ ≤ 4 := by
    have hs := ((weight_sum.subtype (fun i => i ∈ s)).tendsto_cofinite_zero).eventually
      (gt_mem_nhds (by positivity : 0 < 1 / (2*C)^4))
    filter_upwards [hs] with j hj
    have hj' : 1 / scale j ^ 4 < 1 / (2*C)^4 := hj
    have hp := scale_pos j
    have h' : 2*C < scale j := by
      by_contra! hle
      exact hj'.not_ge (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hle 4))
    have hr : scale j ≤ C + 2*(r j p-a) := by
      unfold scale C r
      linarith [le_abs_self a,sq_nonneg (2*p.1-cx j),sq_nonneg (2*p.2-cy j)]
    have hb : 0 < r j p - a := by linarith
    rw [poly_at,Real.norm_eq_abs,inv_div,abs_of_pos (by positivity),div_le_iff₀ hb]
    linarith
  obtain ⟨M,hM⟩ := ((eventually_cofinite.mp hh).image
    (fun j : s => ‖(poly s a p j)⁻¹‖)).bddAbove
  have bd (j : s) : ‖(poly s a p j)⁻¹‖ ≤ max 4 M := by
    by_cases hj : ‖(poly s a p j)⁻¹‖ ≤ 4
    · exact le_max_of_le_left hj
    exact le_max_of_le_right (hM ⟨j,hj,rfl⟩)
  refine IsUnit.of_mul_eq_one (ofNormedAddCommGroupDiscrete _ _ bd) ?_
  exact BoundedContinuousFunction.ext (fun j => mul_inv_cancel₀ (nz j))

lemma inv_at (hu : IsUnit (poly s a p)) (j : s) :
    Ring.inverse (poly s a p) j = scale j / (r j p - a) := by
  have H := congrArg (fun u : Seq s => u j) (Ring.mul_inverse_cancel _ hu)
  change poly s a p j * Ring.inverse (poly s a p) j = 1 at H
  exact (inv_eq_of_mul_eq_one_right H).symm.trans (by rw [poly_at,inv_div])

lemma inverse_analytic (hu : IsUnit (poly s a p)) :
    AnalyticAt ℝ (fun z => Ring.inverse (poly s a z)) p :=
  AnalyticAt.comp (f := poly s a) (g := Ring.inverse) (x := p)
    (analyticAt_inverse hu.unit) (poly_analytic s a p)

end Gases.Approx.Grid

