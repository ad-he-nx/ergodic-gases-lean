module

public import Gases.AnalyticMechanical
public import Gases.Jacobi

@[expose] public section
/-! The scale parameter gives genuinely different interactions. At one fixed
configuration in each model the potential is unbounded below as the cap
radius tends to zero. This also holds for the analytic approximants. -/
noncomputable section
namespace Gases.Approx
open Real Set Filter Topology Pole Surface Trig
set_option maxHeartbeats 600000
attribute [local irreducible] geoLog candidate Surface.A
variable {P F : Scalar} {t e x z : ℝ}

private lemma descending {f : ℝ → ℝ} (hf : Continuous f) (hz : z ∈ Ioo (0:ℝ) (π/2))
    (h : ∀ s ∈ Ioo z (π/2), 0 < -s * deriv f s) : f (π/2) < f z := by
  have hn (s : ℝ) (hs : s ∈ Ioo z (π/2)) : deriv f s < 0 := by
    by_contra! h'
    exact (h s hs).not_ge (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hz.1.trans hs.1).le) h')
  obtain ⟨s,hs,H⟩ := exists_hasDerivAt_eq_slope f (deriv f) hz.2 hf.continuousOn
    (fun s hs => (differentiableAt_of_deriv_ne_zero (hn s hs).ne).hasDerivAt)
  rw [eq_div_iff (sub_pos.mpr hz.2).ne'] at H
  exact sub_neg.mp (H ▸ mul_neg_of_neg_of_pos (hn s hs) (sub_pos.mpr hz.2))

private lemma coordinate_mono (h : SquareProperties F) (hz : z ∈ Ioo (0:ℝ) (π/2)) :
    F (π/2) (π/2) < F z z := by
  have h₁ : F (π/2) z < F z z :=
    descending (f := fun s => F s z)
      (h.smooth.continuous.comp (continuous_id.prodMk (continuous_const (y := z)))) hz
      (fun s hs => h.force₁ s z ((hz.1.trans hs.1).trans_le (le_abs_self _))
        (by simpa [abs_of_pos (hz.1.trans hs.1)] using! hs.2) (by simpa [abs_of_pos hz.1] using! hz.2.le))
  have h₂ : F (π/2) (π/2) < F (π/2) z :=
    descending (f := fun s => F (π/2) s)
      (h.smooth.continuous.comp ((continuous_const (y := π/2)).prodMk continuous_id)) hz
      (fun s hs => h.force₂ (π/2) s ((hz.1.trans hs.1).trans_le (le_abs_self _))
        (by simpa [abs_of_pos (hz.1.trans hs.1)] using! hs.2) (by rw [abs_of_pos (by positivity)]))
  exact h₂.trans h₁

private lemma deepest (d : Data P t e) (hx : x ∈ Ioo (0:ℝ) π) :
    A P t e x 0 < A P t e π 0 := by
  have h := square_properties d
  let z := x/2
  have hz : z ∈ Ioo (0:ℝ) (π/2) :=
    ⟨half_pos hx.1,div_lt_div_of_pos_right hx.2 (by norm_num)⟩
  have H := coordinate_mono h hz
  rw [U,U,add_halves,sub_self,sub_self,show z+z=x from add_halves _,neg_lt_neg_iff] at H
  exact H

theorem large_factor (t M : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ P, Data P t e → M < A P t e π 0 := by
  let g := fun y => M*f (cos (π-y)) (cos 0) t
  have hc : Continuous g := by unfold g f b; fun_prop
  have hz : g 0 < 1 := by norm_num [g,f,b]
  have h' : ∀ᶠ y : ℝ in 𝓝[>] 0, g y < 1 :=
    (hc.continuousAt.eventually (gt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y,hy,hy'⟩ := (h'.and (Ioo_mem_nhdsGT (by positivity : 0 < π/2))).exists
  filter_upwards [Ioo_mem_nhdsGT (half_pos hy'.1)] with e he P d
  have h₀ : 2 < y/e := (lt_div_iff₀ he.1).mpr (by linarith only [he.2])
  have hr : 4 < radius e (π-y) 0 := by
    rw [radius,r2,localCoord,sin_pi_sub,arcsin_sin (by linarith only [hy'.1,pi_pos]) hy'.2.le]
    nlinarith only [h₀,sq_nonneg (localCoord e 0)]
  have heq : A P t e (π-y) 0 = 1/f (cos (π-y)) (cos 0) t :=
    (outside_A_near (x := π-y) (y := 0) d (fun h => hr.not_ge h.2)).eq_of_nhds
  have hp := A_pos P t e (π-y) 0
  rw [heq,one_div_pos] at hp
  refine lt_trans ?_ (deepest d (x := π-y) ⟨by linarith only [hy'.2,pi_pos],sub_lt_self _ hy'.1⟩)
  rw [heq,lt_div_iff₀ hp]
  exact hy

theorem depth (t M : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ P, Data P t e →
      M < A P t e π 0 ∧ V P t e π 0 < -M ∧ U P t e (π/2) (π/2) < -M ∧
      ∀ᶠ n in atTop, M < candidate P t e n π 0 ∧
        (Approximant P t e n → General.V (geoLog P t e n) π 0 < -M ∧
          General.U (geoLog P t e n) (π/2) (π/2) < -M) := by
  filter_upwards [large_factor t (M+2)] with e h P d
  have h₀ := h P d
  have hp : W π = -3/8 := by norm_num [W,Gases.d]
  have hz : W 0 = -3/8 := by norm_num [W,Gases.d]
  refine ⟨by linarith only [h₀],?_,?_,?_⟩
  · rw [V,hp,hz]; linarith only [h₀]
  · rw [U,add_halves,sub_self]; linarith only [h₀]
  filter_upwards [candidate_vanishes d [] 1 one_pos] with n hn
  have hs : |candidate P t e n π 0 - A P t e π 0| < 1 := hn (π,0)
  have hc : M+1 < candidate P t e n π 0 := by linarith only [h₀,(abs_lt.mp hs).1]
  refine ⟨by linarith only [hc],fun ha => ⟨?_,?_⟩⟩
  · rw [ha.wallEq,wallModel,hp,hz]; linarith only [hc]
  rw [ha.squareEq,squareModel,rot,add_halves,sub_self]; linarith only [hc]

end Gases.Approx

