module

public import Gases.Models

public import Gases.New.MaxwellLongScale

@[expose] public section
/-! The two free discretization scales for any exponent below 2/5.
When the angular precision reaches R², its residual error is already
bounded by the mixing term throughout the observation interval. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Long
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {α : ℝ}

def decay (α : ℝ) := 1/2 - 5*α/4

def tolerance (α : ℝ) (n : ℕ) (t : ℝ) := 4000*(1/(1+t)+(n:ℝ)^(-decay α))

lemma decay_pos (ha : α < 2/5) : 0 < decay α := by unfold decay;linarith
lemma growing {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (n:ℝ)^x) atTop atTop :=
  (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop

lemma choose_scale (ha : 0 < α) (ha' : α < 2/5) :
    ∀ᶠ n : ℕ in atTop, ∃ g : Scale, (n:ℝ) = g.N ∧ horizon g = extent α n ∧
      moment₁₀ ≤ g.R ∧
      ∀ t ∈ Icc 0 (horizon g), 1/g.q ≤ (n:ℝ)^(-decay α) + 1/(1+t) := by
  have ht := growing (show 0 < α/2 by positivity)
  have hu := growing (decay_pos ha')
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually (eventually_ge_atTop 100000),
    ht.eventually (eventually_ge_atTop moment₁₀),ht.eventually (eventually_ge_atTop (16/α)),
    hu.eventually (eventually_ge_atTop 100000)] with n hn hr hm hl hq
  let R := (n:ℝ)^(α/2)
  let q := min ((n:ℝ)^(decay α)) (R^2)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh : 100000 ≤ R := hr
  have hR : 0 < R := by linarith
  have hq' : 100000 ≤ q := le_min hq (by nlinarith)
  have ho : R^2 = (n:ℝ)^α := by
    unfold R
    rw [←rpow_mul_natCast hn'.le,show α / 2 * ↑(2:ℕ) = α by push_cast;ring]
  have hx : q^2 * R^5 ≤ (n:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith : 0 ≤ q) (min_le_left _ _) 2) (by positivity : 0 ≤ R^5)) ?_
    unfold R
    rw [← rpow_mul_natCast hn'.le,←rpow_mul_natCast hn'.le,←rpow_add hn',
      show decay α*↑(2:ℕ)+(α/2)*↑(5:ℕ)=1 by unfold decay;push_cast;ring,rpow_one]
  have he : log (n:ℝ) ≤ R^2/8 := by
    apply (log_le_rpow_div hn'.le (show 0 < α/2 by positivity)).trans
    change R/(α/2) ≤ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hi : 16 ≤ R*α := (div_le_iff₀ ha).mp hl
    linarith [mul_le_mul_of_nonneg_right hi hR.le]
  let g : Scale := ⟨n,R,q,hh,hq',min_le_right _ _,hx,he⟩
  refine ⟨g,rfl,show R^2/8 = _ from congrArg (· / 8) ho,hm,?_⟩
  intro t ht
  have hp : 0 < 1+t := by linarith [ht.1]
  change 1 / min _ (R^2) ≤ _
  rcases le_total ((n:ℝ)^(decay α)) (R^2) with h|h
  · rw [min_eq_left h,rpow_neg hn'.le,one_div]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h]
  apply le_add_of_nonneg_of_le (by positivity)
  have ht' : t ≤ R^2/8 := ht.2
  exact one_div_le_one_div_of_le hp (by nlinarith)

end Gases.RingGas.Maxwell.Long
