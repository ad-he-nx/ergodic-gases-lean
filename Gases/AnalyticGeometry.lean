module

public import Gases.AnalyticSums

@[expose] public section
/-! The precise correspondence between the Euclidean lattice and folded
coordinates. In particular no point belongs to two of the lifted circles. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface
set_option maxHeartbeats 600000
variable {e t x y : ℝ} {p : Point} {j k : Index} {P : Scalar}

def first (j : Index) : ℤ := 1 + j.1 + j.2
def second (j : Index) : ℤ := j.1 - j.2

lemma first_c (j : Index) : ((first j):ℝ)*π = cx j := by simp [first,cx]
lemma second_c (j : Index) : ((second j):ℝ)*π = cy j := by simp [second,cy]

lemma small_coords (d : Data P t e) (h : r j p = size e) :
    |p.1-cx j| < π/2 ∧ |p.2-cy j| < π/2 := by
  have he := d.scale
  have hs : size e < (π/2)^2 := by
    unfold size; nlinarith [he.1,he.2,pi_pos]
  unfold r at h
  constructor
  · nlinarith [sq_abs (p.1-cx j),sq_nonneg (p.2-cy j),pi_pos]
  · nlinarith [sq_abs (p.2-cy j),sq_nonneg (p.1-cx j),pi_pos]

private lemma equal_index {m n : ℤ} (hm : |x - m*π| < π/2) (hn : |x - n*π| < π/2) :
    m = n := by
  have lt {i k : ℤ} (hi : |x - i*π| < π/2) (hk : |x - k*π| < π/2) : i ≤ k := by
    by_contra! h
    have hh : (k : ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show k+1 ≤ i by omega)
    linarith [(abs_lt.mp hi).1,(abs_lt.mp hk).2,mul_le_mul_of_nonneg_right hh pi_pos.le]
  exact le_antisymm (lt hm hn) (lt hn hm)

theorem unique (d : Data P t e) (h : r j p = size e) (h' : r k p = size e) : j = k := by
  obtain ⟨a,b⟩ := small_coords d h
  obtain ⟨c,f⟩ := small_coords d h'
  rw [← first_c] at a c
  rw [← second_c] at b f
  have h₁ := equal_index a c
  have h₂ := equal_index b f
  unfold first at h₁
  unfold second at h₂
  exact Prod.ext (by omega) (by omega)

lemma fold_sq {m : ℤ} (h : |x - m*π| < π/2) : fold x ^ 2 = (x - m*π)^2 := by
  have hs : |sin (x - m*π)| = |sin x| := by
    rw [sin_sub_int_mul_pi,← cos_int_mul_pi,abs_mul,abs_cos_int_mul_pi,one_mul]
  have ha := arcsin_sin (abs_lt.mp h).1.le (abs_lt.mp h).2.le
  unfold fold
  rcases abs_eq_abs.mp hs with hh|hh
  · rw [hh] at ha
    rw [ha]
  rw [hh,arcsin_neg] at ha
  rw [← ha,neg_sq]

private lemma cos_prod (x y : ℝ) (m n : ℤ) :
    cos (x-m*π)*cos (y-n*π) = cos (((m+n:ℤ):ℝ)*π) * (cos x*cos y) := by
  rw [cos_sub_int_mul_pi,cos_sub_int_mul_pi,cos_int_mul_pi,
    zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
  ring

lemma near_center (h : |p.1-cx j| < π/2 ∧ |p.2-cy j| < π/2) :
    cos p.1 * cos p.2 < 0 ∧
    fold p.1 ^ 2 + fold p.2 ^ 2 = r j p := by
  rw [← first_c,← second_c] at h
  refine ⟨?_,by rw [r,← first_c,← second_c,fold_sq h.1,fold_sq h.2]⟩
  have H := mul_pos (cos_pos_of_mem_Ioo (abs_lt.mp h.1)) (cos_pos_of_mem_Ioo (abs_lt.mp h.2))
  rw [cos_prod,show ((first j+second j:ℤ):ℝ)*π = (j.1:ℝ)*(2*π)+π by
    unfold first second; push_cast; ring,cos_int_mul_two_pi_add_pi] at H
  linarith

lemma circle_weight (d : Data P t e) (h : r j p = size e) : H p.1 p.2 ≠ 0 := by
  have hn := (near_center (small_coords d h)).1
  intro hh
  rw [H_zero hh] at hn
  exact (mul_self_nonneg _).not_gt hn

private lemma choose (hx : cos x ≠ 0) : ∃ n : ℤ, |x-n*π| < π/2 := by
  obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos x (-(π/2))
  rw [zsmul_eq_mul] at h
  refine ⟨n,abs_lt.mpr ⟨?_,by linarith [h.2]⟩⟩
  refine lt_of_le_of_ne h.1 ?_
  intro he
  have h0 : cos (x-n*π) = 0 := by rw [← he,cos_neg,cos_pi_div_two]
  rw [cos_sub_int_mul_pi] at h0
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) hx h0

theorem cover (d : Data P t e) (h : cos p.1 * cos p.2 < 0) (hr : radius e p.1 p.2 = 1/4) :
    ∃ j, r j p = size e := by
  obtain ⟨m,hm⟩ := choose (left_ne_zero_of_mul h.ne)
  obtain ⟨n,hn⟩ := choose (right_ne_zero_of_mul h.ne)
  have hc := mul_pos (cos_pos_of_mem_Ioo (abs_lt.mp hm)) (cos_pos_of_mem_Ioo (abs_lt.mp hn))
  rw [cos_prod] at hc
  obtain ⟨i,hi|hi⟩ := Int.even_or_odd' (m+n)
  · rw [hi,show ((2*i:ℤ):ℝ)*π = i*(2*π) by push_cast; ring,cos_int_mul_two_pi] at hc
    linarith
  let j : Index := (i,i-n)
  have hf : first j = m := by unfold first j; dsimp; omega
  have hg : second j = n := by unfold second j; dsimp; omega
  have hs := fold_radius e p.1 p.2
  rw [hr,show (4:ℝ)*(1/4)=1 by norm_num,Cap.coord,div_eq_iff (size_pos d).ne',one_mul] at hs
  exact ⟨j,by rw [r,← first_c,← second_c,hf,hg,← fold_sq hm,← fold_sq hn]; exact hs⟩

lemma circle_local (d : Data P t e) (h : r j p = size e) :
    (fun z : Point => A P t e z.1 z.2) =ᶠ[𝓝 p] loc e j := by
  have hp := size_pos d
  have hc := small_coords d h
  have c₁ : Continuous (fun z : Point => |z.1-cx j|) := by fun_prop
  have c₂ : Continuous (fun z : Point => |z.2-cy j|) := by fun_prop
  have c₃ : Continuous (fun z : Point => r j z / size e) := by unfold r; fun_prop
  have ha : r j p / size e < min (1+size e/8) 4 := by
    rw [h,div_self hp.ne']; exact lt_min (by linarith) (by norm_num)
  filter_upwards [c₁.continuousAt.eventually (gt_mem_nhds hc.1),
    c₂.continuousAt.eventually (gt_mem_nhds hc.2),c₃.continuousAt.eventually (gt_mem_nhds ha)]
    with z h₁ h₂ h₃
  obtain ⟨neg,eq⟩ := near_center (j := j) (p := z) ⟨h₁,h₂⟩
  obtain ⟨ha',hb⟩ := lt_min_iff.mp h₃
  have hs := fold_radius e z.1 z.2
  rw [Cap.coord,eq] at hs
  have hu : radius e z.1 z.2 ≤ 1 := by linarith
  rw [A,exact_core d neg hu]
  change exp (2*Cap.radial (size e) ((fold z.1^2+fold z.2^2)/size e)) = _
  rw [eq,Cap.radial_inner hp (div_nonneg (r_nn _ _) hp.le) ha'.le,loc,Cap.phi,offset]
  congr 1
  have hr := r_nn j z
  field_simp
  ring

end Gases.Approx.Grid

