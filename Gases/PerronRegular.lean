module

public import Gases.PerronQuadratic

@[expose] public section
/-! A family of stable orbits with second-order Taylor control on the
parameter line. The estimates are uniform on the chosen closed interval. -/
noncomputable section
namespace Gases.Perron
open Real Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace Bounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {η K L : ℝ} {F : ℕ → E → E} {A : ℕ → E →L[ℝ] E}
    {P Q : ℕ → ℕ → E →L[ℝ] E} (h : Bounds η K L F A P Q)
include h

theorem regular_family (hd : ∀ w : ℕ →ᵇ E, ∃ D, Linearizes η L F A w D)
    {v : E} (hv : ‖v‖ = 1) :
    ∃ (r C R : ℝ) (u : E → ℕ → E) (z : ℝ → E), Family η r C F (P 0 0) u ∧ 0 < R ∧
      ∀ s t : ℝ, |s| ≤ r → |t| ≤ r →
        ‖(u (s • v) 0 - u (t • v) 0) - (s-t) • z t‖ ≤ R * |s-t|^2 := by
  obtain ⟨r₀,w,hr₀,H,J⟩ := h.green_family
  have hk := h.k
  have hf := h.factor_pos
  let r := min r₀ ((1/2)/(factor η K L * (2*K)))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hw (a : E) (ha : ‖a‖ ≤ r) := H a (ha.trans (min_le_left _ _))
  have hl (a b : E) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :=
    J a b (ha.trans (min_le_left _ _)) (hb.trans (min_le_left _ _))
  let C := max (2*K) (factor η K L * (2*K)^2)
  have fam : Family η r C F (P 0 0) (fun a => orbit η (w a)) := by
    refine ⟨h.eta,hr,lt_max_of_lt_left (by positivity),?_,?_,?_,?_⟩
    · intro n
      have hz := (hw 0 (by simpa using! hr.le)).1
      rw [norm_zero,mul_zero] at hz
      have he := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
      simp [orbit,he]
    · intro a ha
      exact h.green_motion (hw a ha).2
    · intro a b ha hb n
      rw [orbit_sub]
      refine (orbit_norm η (w a-w b) n).trans ?_
      have hC : 2*K ≤ C := le_max_left _ _
      rw [mul_comm C,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hl a b ha hb).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))) (decay_pos η n).le
    · intro a b ha hb
      have hg := h.green_tangent (hw a ha).2 (hw b hb).2 (hw a ha).1 (hw b hb).1 (hl a b ha hb)
      have hC : factor η K L * (2*K)^2 ≤ C := le_max_right _ _
      exact hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
        (norm_nonneg _))
  let R := 2 * factor η K L * (2*K)^2
  have norm (s : ℝ) : ‖s • v‖ = |s| := by rw [norm_smul,hv,mul_one,Real.norm_eq_abs]
  have ex (t : ℝ) : ∃ z : E, |t| ≤ r → ∀ s : ℝ, |s| ≤ r →
      ‖(orbit η (w (s • v)) 0 - orbit η (w (t • v)) 0) - (s-t) • z‖ ≤ R * |s-t|^2 := by
    by_cases ht : |t| ≤ r
    · have htv : ‖t • v‖ ≤ r := by rwa [norm]
      have hs : factor η K L * ‖w (t • v)‖ ≤ 1/2 := by
        refine (mul_le_mul_of_nonneg_left (hw _ htv).1 hf.le).trans ?_
        have H' := (le_div_iff₀ (by positivity : 0 < factor η K L * (2*K))).mp
          (htv.trans (min_le_right _ _))
        linarith
      obtain ⟨D,hD⟩ := hd (w (t • v))
      obtain ⟨z,hz⟩ := h.linear_fixed hD.1 hs v
      refine ⟨orbit η z 0,fun _ s hs' => ?_⟩
      have hsv : ‖s • v‖ ≤ r := by rwa [norm]
      have Q := h.quadratic hD hs (hw _ htv).2 (hw _ hsv).2 hz
      have H' := hl _ _ hsv htv
      rw [← sub_smul,norm] at H'
      rw [orbit_sub,← orbit_smul,orbit_sub]
      refine (orbit_norm η _ 0).trans ?_
      rw [decay,Nat.cast_zero,mul_zero,exp_zero,one_mul]
      refine Q.trans ?_
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) H' 2)
        (by positivity)).trans_eq ?_
      rw [mul_pow,← mul_assoc]
    · exact ⟨0,fun h => False.elim (ht h)⟩
  refine ⟨r,C,R,_,fun t => (ex t).choose,fam,by unfold R; positivity,?_⟩
  intro s t hs ht
  exact (ex t).choose_spec ht s hs

end Bounds
end Gases.Perron
