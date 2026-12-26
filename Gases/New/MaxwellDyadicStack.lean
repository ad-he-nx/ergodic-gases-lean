module

public import Gases.New.MaxwellDyadicBand

@[expose] public section
/-! A logarithmic number of dyadic bands. The added second moments
form a geometric series independently of the final time. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {h L T : ℝ}

lemma staircase (hh : 0 < h) (hl : 1 ≤ L) (m : ℕ) (hp : (2^m * L)*h ≤ 1/4) :
    ∃ K : Kernel h, K.radius ≤ 128*((m:ℝ)+1) ∧
      K.energy ≤ 128/L - 64/(2^m * L) ∧
      ∀ t ∈ Icc L (2^(m+1)*L), |K.mode t| ≤ exp (-t) := by
  have ht : 0 < L := by linarith
  induction m with
  | zero =>
    rw [pow_zero,one_mul] at hp
    obtain ⟨K,hr,he,_,hc⟩ := band (Kernel.atomic h) hh hl hp
    have hz : (Kernel.atomic h).energy = 0 := by
      change step h 0 ^ 2 = 0
      rw [step_zero];norm_num
    have hz' : (Kernel.atomic h).radius = 0 := rfl
    refine ⟨K,by simpa only [Nat.cast_zero,zero_add,mul_one,hz'] using! hr,?_,by simpa using! hc⟩
    rw [hz,zero_add] at he
    rw [pow_zero,one_mul]
    exact he.trans_eq (by ring)
  | succ m ih =>
    rw [pow_succ 2 m] at hp
    have hb : (2^m*L)*h ≤ 1/4 := by linarith
    obtain ⟨K,hr,he,hc⟩ := ih hb
    have hm : 1 ≤ 2^m*2*L :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (by norm_num)) hl
    obtain ⟨U,hu,hv,hw,hb⟩ := band K hh hm hp
    refine ⟨U,?_,?_,?_⟩
    · rw [Nat.cast_succ];linarith
    · rw [pow_succ]
      have h : 64/(2^m*L) = 2*(64/(2^m*2*L)) := by ring
      linarith
    · intro t h
      by_cases ht : t ≤ 2^(m+1)*L
      · exact (hw t).trans (hc t ⟨h.1,ht⟩)
      rw [pow_succ 2 m] at ht
      exact hb t ⟨(not_le.mp ht).le,by rw [show 2*(2^m*2*L)=2^(m+1+1)*L by ring];exact h.2⟩

lemma kernel_exists (hh : 0 < h) (hl : 1 ≤ L) (ht : L ≤ T) (hp : T*h ≤ 1/4) :
    ∃ K : Kernel h, K.radius ≤ 256*log T + 128 ∧ K.energy ≤ 128/L ∧
      ∀ t ∈ Icc L T, |K.mode t| ≤ exp (-t) := by
  have hh' : 0 < L := by linarith
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near ((one_le_div hh').mpr ht)
    (by norm_num : (1:ℝ)<2)
  rw [le_div_iff₀ hh'] at hm
  rw [div_lt_iff₀ hh'] at hm'
  obtain ⟨K,hr,he,hc⟩ := staircase hh hl m
    ((mul_le_mul_of_nonneg_right hm hh.le).trans hp)
  have he' : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [log_div one_ne_zero (by norm_num),log_one] at h
    linarith
  have hs : (2:ℝ)^m ≤ T := (le_mul_of_one_le_right (by positivity) hl).trans hm
  have h := log_le_log (by positivity) hs
  rw [log_pow] at h
  refine ⟨K,by linarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) m)],
    he.trans (sub_le_self _ (by positivity)),?_⟩
  exact fun t h => hc t ⟨h.1,h.2.trans hm'.le⟩

end Gases.RingGas.Maxwell.Dyadic
