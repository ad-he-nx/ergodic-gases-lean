module

public import Gases.New.ScatterMoments

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

lemma sincos_lip {a b k H : ℝ} (ha : |a| ≤ H) (hb : |b| ≤ H) (hk : 0 ≤ k) (x y : ℝ) :
    |(a*sin (k*x)-b*cos (k*x)) - (a*sin (k*y)-b*cos (k*y))| ≤ 2*H*k*|x-y| := by
  rw [sub_sub_sub_comm,←mul_sub,←mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have h (u : ℝ) (hu : |u| ≤ H) {d : ℝ} (hd : |d| ≤ |k*x-k*y|) :
      |u| * |d| ≤ H*(k*|x-y|) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg hk] at hd
    exact mul_le_mul hu hd (abs_nonneg _) ((abs_nonneg _).trans hu)
  exact (add_le_add (h _ ha (abs_sin_sub_sin_le _ _))
    (h _ hb (abs_cos_sub_cos_le _ _))).trans (le_of_eq (by ring))
namespace Data
variable (h : Data κ ε)

def electric (t x : ℝ) : ℝ := field (freeLaw ε 0) κ (X h.d t) (x:Angle)

lemma electric_eq (t x : ℝ) :
    h.electric t x = κ * (2*(h.momentWave 2 0 t * sin (2*x) -
      h.momentWave 2 (-(π/2)) t * cos (2*x)) -
      (h.momentWave 1 0 t * sin x - h.momentWave 1 (-(π/2)) t * cos x)) := by
  have hc : Continuous (fun p : Particle => kern κ ((x:Angle)-p.1)) :=
    (kern_cont κ).comp ((continuous_const (y := (x : Angle))).sub continuous_fst)
  have he : h.electric t x = ∫ p, kern κ ((x:Angle) - p.1) ∂h.law t := by
    rw [law,integral_map (h.profile_space _).measurable.aemeasurable hc.aestronglyMeasurable]
    rfl
  have H (p : Particle) : kern κ ((x:Angle) - p.1) =
      κ * (2*(wave 2 0 p.1 * sin (2*x) - wave 2 (-(π/2)) p.1 * cos (2*x)) -
        (wave 1 0 p.1 * sin x - wave 1 (-(π/2)) p.1 * cos x)) := by
    have e : kern κ ((x:Angle)-p.1) = K κ (x - arg p.1) := by
      rw [←kern_eq,AddCircle.coe_sub,arg_coe]
    rw [e,K,mul_sub (2:ℝ) x,sin_sub,sin_sub]
    change _ = κ * (2*(cos (2*arg p.1+0) * sin (2*x) - cos (2*arg p.1+ -(π/2)) * cos (2*x)) -
        (cos (1*arg p.1+0)*sin x - cos (1*arg p.1+ -(π/2))*cos x))
    simp only [one_mul,add_zero,←sub_eq_add_neg,cos_sub_pi_div_two]
    ring
  have hi (k a : ℝ) : Integrable (fun p : Particle => wave k 0 p.1 * sin a -
      wave k (-(π/2)) p.1 * cos a) (h.law t) := ((wave_int (μ := h.law t) k 0).mul_const (sin a)).sub
    ((wave_int k (-(π/2))).mul_const (cos a))
  rw [he]
  simp_rw [H]
  rw [integral_const_mul,integral_sub ((hi 2 (2*x)).const_mul 2) (hi 1 x),
    integral_const_mul,integral_sub ((wave_int _ _).mul_const _) ((wave_int _ _).mul_const _),
    integral_sub ((wave_int _ _).mul_const _) ((wave_int _ _).mul_const _)]
  simp only [integral_mul_const,momentWave]
lemma harmonic_decay (k θ t : ℝ) (hk : k=1 ∨ k=2) :
    |h.momentWave k θ t| ≤ ε * exp (-t) := by
  rcases hk with rfl|rfl
  · exact h.wave_decay t θ
  · exact (h.second_wave _ _).trans (mul_le_mul_of_nonneg_right
      (by linarith [h.small_bound,h.pos]) (exp_pos _).le)

lemma amp_bound (k θ : ℝ) (hk : k=1 ∨ k=2) (z : ℝ × Unit) :
    |exp (τ z) * h.momentWave k θ (2*τ z)| ≤ ε * exp (-τ z) := by
  rw [abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (h.harmonic_decay _ _ _ hk) (exp_pos (τ z)).le).trans
  rw [mul_left_comm,←exp_add,show τ z + -(2*τ z) = -τ z by ring]

def amplitude (k θ : ℝ) (hk : k=1 ∨ k=2) : Line :=
  .ofNormedAddCommGroup (fun z => exp (τ z) * h.momentWave k θ (2*τ z))
    (τ_cont.rexp.mul ((h.momentWave_cont k θ hk).comp (continuous_const.mul τ_cont))) ε
    (fun z => by
      rw [Real.norm_eq_abs]
      exact (h.amp_bound _ _ hk z).trans (mul_le_of_le_one_right h.pos.le
        (exp_le_one_iff.mpr (neg_nonpos.mpr (τ_nonneg z)))))

end Data
end Gases.RingGas.Scattering

