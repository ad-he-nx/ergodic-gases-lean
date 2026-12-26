module

public import Gases.QuotientFlows

@[expose] public section
/-! Specular reflection, including the two one-sided velocities at a wall. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Filter Topology
def wallFold (x : ℝ) := arccos (cos x)

lemma fold_range (x : ℝ) : wallFold x ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
lemma fold_even (x : ℝ) : wallFold (-x) = wallFold x := by simp [wallFold]
lemma fold_period (x : ℝ) : wallFold (x+2*π) = wallFold x := by simp [wallFold]
lemma fold_id {x : ℝ} (h : x ∈ Icc 0 π) : wallFold x = x := arccos_cos h.1 h.2

variable {f : ℝ → ℝ} {t v : ℝ}

lemma corner_deriv (h : HasDerivAt f v t) :
    HasDerivWithinAt (fun s => |f s-f t|) (-|v|) (Iio t) t ∧
    HasDerivWithinAt (fun s => |f s-f t|) |v| (Ioi t) t := by
  constructor
  · rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    apply ((h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).abs.neg).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have H : s < t := hs
    simp [slope_def_field,abs_div,abs_of_neg (sub_neg.mpr H)]
    rw [← div_neg_eq_neg_div,neg_sub]
  · rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    apply ((h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).abs).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have H : t < s := hs
    simp [slope_def_field,abs_div,abs_of_pos (sub_pos.mpr H)]

def Specular (f : ℝ → ℝ) (v t : ℝ) : Prop :=
  (wallFold (f t) = 0 →
    HasDerivWithinAt (wallFold ∘ f) (-|v|) (Iio t) t ∧
    HasDerivWithinAt (wallFold ∘ f) |v| (Ioi t) t) ∧
  (wallFold (f t) = π →
    HasDerivWithinAt (wallFold ∘ f) |v| (Iio t) t ∧
    HasDerivWithinAt (wallFold ∘ f) (-|v|) (Ioi t) t)

theorem specular (h : HasDerivAt f v t) : Specular f v t := by
  obtain ⟨hl,hr⟩ := corner_deriv h
  have near : ∀ᶠ s in 𝓝 t, |f s - f t| < π :=
    (h.continuousAt.sub continuousAt_const).abs.eventually (gt_mem_nhds (by simpa using! pi_pos))
  have cosdiff (s : ℝ) (a : cos (f t) = 1 ∨ cos (f t) = -1) :
      cos |f s-f t| = cos (f s) * cos (f t) := by
    have hz : sin (f t) = 0 := by
      have := sin_sq_add_cos_sq (f t)
      rcases a with h|h <;> nlinarith
    rw [cos_abs,cos_sub,hz,mul_zero,add_zero]
  constructor
  · intro h₀
    have a := (cos_le_one (f t)).antisymm (arccos_eq_zero.mp h₀)
    have eq : wallFold ∘ f =ᶠ[𝓝 t] fun s => |f s-f t| := by
      filter_upwards [near] with s hs
      have e := cosdiff s (.inl a)
      rw [a,mul_one] at e
      rw [Function.comp_apply,wallFold,← e,arccos_cos (abs_nonneg _) hs.le]
    exact ⟨hl.congr_of_eventuallyEq (eq.filter_mono nhdsWithin_le_nhds) eq.eq_of_nhds,
      hr.congr_of_eventuallyEq (eq.filter_mono nhdsWithin_le_nhds) eq.eq_of_nhds⟩
  · intro hπ
    have a := (arccos_eq_pi.mp hπ).antisymm (neg_one_le_cos (f t))
    have eq : wallFold ∘ f =ᶠ[𝓝 t] fun s => π-|f s-f t| := by
      filter_upwards [near] with s hs
      have e := cosdiff s (.inr a)
      rw [a,mul_neg_one] at e
      rw [Function.comp_apply,wallFold,← neg_eq_iff_eq_neg.mpr e,arccos_neg,
        arccos_cos (abs_nonneg _) hs.le]
    have h' := (hl.const_sub π).congr_of_eventuallyEq (eq.filter_mono nhdsWithin_le_nhds)
      eq.eq_of_nhds
    rw [neg_neg] at h'
    exact ⟨h',(hr.const_sub π).congr_of_eventuallyEq (eq.filter_mono nhdsWithin_le_nhds)
      eq.eq_of_nhds⟩

theorem interval_specular {P : ℝ → ℝ → ℝ} {e : ℝ} {I : ℝ → State → State}
    (d : Data P t e) (g : Mech (metricLog P t e) wallK I) (p : State) (s : ℝ) :
    let q := unfoldInterval (metricLog P t e) I p
    Specular q.x (q.u s) s ∧ Specular q.y (q.v s) s := by
  have a := unfolded_hamilton d g p s
  simpa only [show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] using!
    And.intro (specular a.dx) (specular a.dy)

end Gases.Surface
