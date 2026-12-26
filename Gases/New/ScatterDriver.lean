module

public import Gases.New.ScatterElectric
public import Gases.New.ScatterTrig
public import Gases.New.ScatterRescale

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 800000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

namespace Data
variable (h : Data κ ε)

lemma electric_lip (t x y : ℝ) :
    |h.electric t x - h.electric t y| ≤ (3/200) * exp (-t) * |x-y| := by
  have H := sincos_lip (h.second_wave 0 t) (h.second_wave (-(π/2)) t)
    (show (0:ℝ) ≤ 2 by norm_num) x y
  have I := sincos_lip (h.harmonic_decay 1 0 t (Or.inl rfl))
    (h.harmonic_decay 1 (-(π/2)) t (Or.inl rfl)) (show (0:ℝ) ≤ 1 by norm_num) x y
  simp only [one_mul,mul_one] at I
  rw [h.electric_eq,h.electric_eq,←mul_sub,abs_mul,abs_of_pos h.small.1,
    sub_sub_sub_comm,←mul_sub]
  have hk := h.small.1
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hk.le).trans
  rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2)) I) hk.le).trans
  have he := h.pos
  have he' : κ * (16*(κ*ε) + 2*ε) ≤ 3/200 := by
    have hu := mul_le_mul_of_nonneg_right h.small.2
      (show 0 ≤ 16*(κ*ε) + 2*ε by positivity)
    linarith [h.half,h.small_bound]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he' (exp_pos (-t)).le) (abs_nonneg (x-y)))
  exact le_of_eq (by ring)
abbrev Input := (ℝ × ℝ) × Line

def phaseLift (p : Input) (z : ℝ × Unit) := p.1.1 + 2*τ z*p.1.2 + exp (-τ z)*p.2 z

def Represents (h : Data κ ε) (H : Input → Line) :=
  ∀ p z, H p z = exp (τ z) * h.electric (2*τ z) (phaseLift p z)

lemma smooth_electric :
    ∃ H : Input → Line, ContDiff ℝ ∞ H ∧ h.Represents H := by
  have E (k θ φ : ℝ) (hk : k=1 ∨ k=2) :
      ∃ f : Input → Line, ContDiff ℝ ∞ f ∧ ∀ p z,
        f p z = (exp (τ z) * h.momentWave k θ (2*τ z)) * cos (k*phaseLift p z+φ) :=
    smooth_trig (h.amplitude k θ hk) k φ ε (h.amp_bound k θ hk)
  obtain ⟨f,hf,ef⟩ := E 2 0 (-(π/2)) (Or.inr rfl)
  obtain ⟨g,hg,eg⟩ := E 2 (-(π/2)) 0 (Or.inr rfl)
  obtain ⟨j,hj,ej⟩ := E 1 0 (-(π/2)) (Or.inl rfl)
  obtain ⟨l,hl,el⟩ := E 1 (-(π/2)) 0 (Or.inl rfl)
  refine ⟨fun p => κ • ((2:ℝ) • (f p - g p) - (j p - l p)),?_,?_⟩
  · have hκ : ContDiff ℝ ∞ (fun _ : Input => κ) := contDiff_const
    have h2 : ContDiff ℝ ∞ (fun _ : Input => (2:ℝ)) := contDiff_const
    exact hκ.smul ((h2.smul (hf.sub hg)).sub (hj.sub hl))
  intro p z
  simp only [BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sub_apply,
    smul_eq_mul,ef,eg,ej,el,h.electric_eq,one_mul,add_zero,←sub_eq_add_neg,cos_sub_pi_div_two]
  ring

end Data
end Gases.RingGas.Scattering

