module

public import PairSums.TieObstruction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
/-! Full-period integral inequality for the mass Laplacian. -/
noncomputable section

namespace PairSums.Tie
open Set Real MeasureTheory

variable {E : ℝ} {f g h : ℝ → ℝ} (hf : Profile f) (hg : Profile g) (hh : Profile h)
  (hp : Positive E f g h)

theorem Profile.c₁ (hf : Profile f) : Continuous (deriv f) :=
  hf.smooth.differentiable_deriv_two.continuous

theorem Profile.c₂ (hf : Profile f) : Continuous (deriv (deriv f)) :=
  (hf.smooth.deriv' (n := 1)).continuous_deriv_one

theorem Profile.period (hf : Profile f) (x : ℝ) : deriv f (x + 2 * π) = deriv f x := by
  have he := deriv_comp_add_const f (2 * π) x
  rw [show (fun s => f (s + 2 * π)) = f from funext hf.periodic] at he
  exact he.symm

include hf hg hh hp in
theorem flux_period (a b c : ℝ) : flux a b c (logFactor E f g h) (2 * π) = 0 := by
  have he := hg.period 0
  rw [zero_add, hg.zero] at he
  simp [flux, log_u hf hh hp, log_v hg hh hp, hf.tie, he, show 2*π-π = π by ring, hh.tie]

include hg hh in
theorem opposite_signs {v : ℝ} (hv : v ∈ Ioc 0 (2*π)) :
    deriv g v * deriv h (v-π) ≤ 0 := by
  rcases lt_trichotomy v π with hlt | rfl | hgt
  · rw [show v-π = -(π-v) by ring, hh.odd]
    exact mul_nonpos_of_nonneg_of_nonpos (hg.nonneg ⟨hv.1,hlt⟩)
      (neg_nonpos.mpr (hh.nonneg ⟨sub_pos.mpr hlt,sub_lt_self _ hv.1⟩))
  · simp [hg.tie]
  · have he := hg.period (-(2*π-v))
    rw [show -(2*π-v)+2*π = v by ring,hg.odd] at he
    rw [he]
    rcases hv.2.eq_or_lt with he' | hlt
    · simp [he',hg.zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hg.nonneg ⟨by linarith,by linarith⟩))
      (hh.nonneg ⟨by linarith,by linarith⟩)

/-- The signed remainder left after integrating a tangential derivative around the tie. -/
def remainder (E : ℝ) (f g h : ℝ → ℝ) (v : ℝ) :=
  (deriv (deriv f) π * factor E f g h π v + deriv g v * deriv h (v-π)) /
    factor E f g h π v ^ 2

include hg hh hp in
theorem remainder_continuous : Continuous (remainder E f g h) := by
  have hc : Continuous (factor E f g h π) :=
    continuous_iff_continuousAt.mpr fun x => (factor_v hg hh E f π x).continuousAt
  exact ((continuous_const.mul hc).add
      (hg.c₁.mul (hh.c₁.comp (continuous_id.sub continuous_const)))).div
    (hc.pow 2) (fun v => (sq_pos_of_pos (hp _ v)).ne')

include hf hg hh hp in
theorem integral_remainder_negative :
    (∫ v in (0:ℝ)..2*π, remainder E f g h v) < 0 := by
  have hle : ∀ v ∈ Ioc 0 (2*π), remainder E f g h v ≤ 0 := fun v hv =>
    div_nonpos_of_nonpos_of_nonneg
      (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hf.second_nonpos (hp π v).le)
        (opposite_signs hg hh hv)) (sq_nonneg _)
  obtain ⟨v,hv,hgv,hhv⟩ := hg.overlap hh
  have hlt : remainder E f g h v < 0 :=
    div_neg_of_neg_of_pos (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonpos_of_nonneg hf.second_nonpos (hp π v).le)
      (mul_neg_of_pos_of_neg hgv hhv)) (sq_pos_of_pos (hp _ _))
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (g := fun _ => (0:ℝ)) (mul_pos two_pos pi_pos)
      (remainder_continuous hg hh hp).continuousOn continuousOn_const hle
      ⟨v,⟨hv.1.le,by linarith [hv.2,pi_pos]⟩,hlt⟩

include hf hg hh hp in
theorem flux_continuous_deriv (a b c : ℝ) :
    Continuous (deriv (flux a b c (logFactor E f g h))) := by
  have hc : Continuous (factor E f g h π) :=
    continuous_iff_continuousAt.mpr fun x => (factor_v hg hh E f π x).continuousAt
  have hu : Continuous (fun v => dv (du (logFactor E f g h)) π v) := by
    unfold dv
    simp_rw [(log_uv hf hg hh hp π _).deriv]
    have h₁ := hg.c₁
    have h₂ := hh.c₁
    have h₃ := hh.c₂
    exact Continuous.div (by fun_prop) (hc.pow 2) (fun v => (sq_pos_of_pos (hp _ v)).ne')
  have hv : Continuous (fun v => dv (dv (logFactor E f g h)) π v) := by
    change Continuous (deriv (dv (logFactor E f g h) π))
    rw [show deriv (dv (logFactor E f g h) π) = _ from
      funext fun v => (log_vv hg hh hp π v).deriv]
    have h₁ := hg.c₁
    have h₂ := hh.c₁
    have h₃ := hh.c₂
    have h₄ := hg.c₂
    exact Continuous.div (by fun_prop) (hc.pow 2) (fun v => (sq_pos_of_pos (hp _ v)).ne')
  rw [show deriv (flux a b c (logFactor E f g h)) = _ from
    funext fun v => (flux_deriv hf hg hh hp a b c v).deriv]
  exact (continuous_const.mul hu).add (continuous_const.mul hv)

include hf hg hh hp in
theorem laplace_integral (a b c : ℝ) :
    (∫ v in (0:ℝ)..2*π, laplace a b c (logFactor E f g h) π v) =
      a * ∫ v in (0:ℝ)..2*π, remainder E f g h v := by
  have hd := (flux_continuous_deriv hf hg hh hp a b c).intervalIntegrable (μ := volume) 0 (2*π)
  have he := ((remainder_continuous hg hh hp).intervalIntegrable (μ := volume) 0 (2*π)).const_mul a
  simp_rw [flux_identity hf hg hh hp a b c]
  change (∫ v in (0:ℝ)..2*π, deriv (flux a b c (logFactor E f g h)) v + a * remainder E f g h v) = _
  rw [intervalIntegral.integral_add hd he, intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (flux_deriv hf hg hh hp a b c x).differentiableAt) hd,
    flux_zero hf hg hh hp, flux_period hf hg hh hp, sub_zero, zero_add]
  exact intervalIntegral.integral_const_mul a (remainder E f g h)

include hf hg hh hp in
/-- The integral is strictly negative, even if the forces vanish on positive-measure sets. -/
theorem laplace_integral_negative {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (∫ v in (0:ℝ)..2*π, laplace a b c (logFactor E f g h) π v) < 0 := by
  rw [laplace_integral hf hg hh hp]
  exact mul_neg_of_pos_of_neg ha (integral_remainder_negative hf hg hh hp)

end PairSums.Tie
