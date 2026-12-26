module

public import Gases.New.MaxwellAtlas

@[expose] public section
/-! A common class of functions for the transport error, momentum
and the quadratic kinetic observation. The tail uses a tenth moment. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε T : ℝ} {f : Particle → ℝ}

structure Reader (r : ℝ) (f : Particle → ℝ) : Prop where
  cont : Continuous f
  growth : ∀ x, |f x| ≤ 6 + x.2^2
  local_eq : ∀ (i : Site r) (x y : Particle), x ∈ region i → y ∈ region i →
    |f x - f y| ≤ 2/r^21

lemma readProbe (hr : 10 ≤ r) (F : Probe) : Reader r F.eval := by
  refine ⟨F.cont,fun x => ?_,fun i x y hx hy => ?_⟩
  · nlinarith [F.bound x.1 x.2,sq_nonneg (|x.2|-1/2),sq_abs x.2]
  · have hh : 0 < r := by linarith
    have H := region_close hr i hx hy
    apply (F.lip _ _).trans
    rw [cost,Real.dist_eq]
    apply (add_le_add H.1 H.2).trans
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) hr 3]

lemma readSquare (hr : 10 ≤ r) : Reader r (fun x => x.2^2) := by
  refine ⟨by fun_prop,fun x => ?_,fun i x y hx hy => ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _)];linarith
  · have hh : 0 < r := by linarith
    have hu : |x.2+y.2| ≤ r^3+r^3 := (abs_add_le _ _).trans (add_le_add hx.1 hy.1)
    rw [sq_sub_sq,abs_mul]
    apply (mul_le_mul hu (region_close hr i hx hy).2 (abs_nonneg _) (by positivity)).trans_eq
    field_simp
    ring

lemma readVelocity (hr : 10 ≤ r) : Reader r Prod.snd := by
  apply readProbe hr (F := ⟨Prod.snd,?_,rfl⟩)
  intro x y
  rw [← Real.dist_eq,cost]
  exact le_add_of_nonneg_left dist_nonneg

lemma readOne (hr : 10 ≤ r) : Reader r (fun _ => 1) := by
  have hh : 0 < r := by linarith
  refine ⟨continuous_const,fun x => ?_,fun _ _ _ _ _ => ?_⟩
  · rw [abs_one]; nlinarith
  · rw [sub_self,abs_zero]; positivity

def moment₁₀ := ∫ v : ℝ, ‖v‖^10 ∂normal
lemma moment_i : Integrable (fun v : ℝ => ‖v‖^10) normal :=
  MemLp.integrable_norm_pow (p := 10)
    (memLp_id_gaussianReal' _ (by norm_num)) (by norm_num)
lemma moment_nn : 0 ≤ moment₁₀ := integral_nonneg (by intro x; positivity)

lemma Reader.int (he : |ε| ≤ 1) (T : ℝ) (hf : Reader r f) : Integrable f (freeLaw ε T) := by
  apply freeLaw_i he
  exact ((integrable_const 6).add velocity_sq_integrable).mono' hf.cont.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf.growth x)

lemma Reader.cap (hr : 10 ≤ r) (hf : Reader r f) {x : Particle} (hx : x ∈ core r) :
    |f x| ≤ 2*r^6 := by
  have h := pow_le_pow_left₀ (abs_nonneg x.2) hx 2
  rw [sq_abs] at h
  linarith [hf.growth x,pow_le_pow_left₀ (by norm_num) hr 6]

lemma Reader.tail (hr : 10 ≤ r) (he : |ε| ≤ 1) (T : ℝ) (hf : Reader r f) :
    |∫ x in (core r)ᶜ, f x ∂freeLaw ε T| ≤ 7*moment₁₀/r^24 := by
  have hh : 0 < r := by linarith
  have hm := freeLaw_snd he T
  have hi : Integrable (fun x : Particle => ‖x.2‖^10) (freeLaw ε T) :=
    (hm.integrable_comp moment_i.aestronglyMeasurable).mpr moment_i
  have hu : ∫ x, ‖x.2‖^10 ∂freeLaw ε T = moment₁₀ := by
    rw [← integral_map (f := fun v : ℝ => ‖v‖^10) hm.aemeasurable (by rw [hm.map_eq]; exact moment_i.aestronglyMeasurable),
      hm.map_eq]
    rfl
  rw [← integral_indicator (core_meas _).compl,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (hi.const_mul (7/r^24)) ?_).trans_eq
  · rw [integral_const_mul,hu];ring
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ (core r)ᶜ
  · rw [indicator_of_mem hx,Real.norm_eq_abs,Real.norm_eq_abs]
    have hv : r^3 < |x.2| := lt_of_not_ge hx
    have h₀ : 1 ≤ x.2^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
        (show 1 ≤ |x.2| by linarith [pow_le_pow_left₀ (by norm_num) hr 3]) 2
      simpa only [one_pow,sq_abs] using! h
    apply (hf.growth x).trans
    field_simp
    have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hv.le 8) (sq_nonneg x.2)
    have h₂ : |x.2|^8*x.2^2=|x.2|^10 := by
      rw [← sq_abs x.2,←pow_add]
    linarith [mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ r^24)]
  · rw [indicator_of_notMem hx,norm_zero]; positivity

end Gases.RingGas.Maxwell
