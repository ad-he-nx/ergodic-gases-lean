module

public import Gases.New.MaxwellDyadicSetup

@[expose] public section
/-! Any target exponent strictly below one is attainable. The Gaussian
quadrature is computed with nominal size n⁷. The true population
constraint only sees the much shorter convolved velocity interval. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology


def precision (α : ℝ) := min (α/2) ((1-α)/5)
def tolerance (α : ℝ) (n : ℕ) (t : ℝ) := 16000*(1/(1+t)+(n:ℝ)^(-precision α))

variable {α : ℝ}

lemma precision_pos (ha : 0 < α) (ha' : α < 1) : 0 < precision α :=
  lt_min (by positivity) (by linarith)

lemma realize {m R q : ℝ} (hq : 100000 ≤ q) (hR : moment₁₀ ≤ R) (hf : q ≤ R)
    (hr : 32*q^5*R^2 ≤ m) (hc : 1024*log m ≤ q) :
    ∃ s : Design, m = s.M ∧ s.T = R^2/8 ∧ s.q = q := by
  have h₀ : 0 < q := by linarith
  have h₁ : 1 ≤ q := by linarith
  have ht : q ≤ R := hf
  have ht' : 0 < R := by linarith
  have hR' : R ≤ m := le_trans (by nlinarith : R ≤ R^2)
    ((le_mul_of_one_le_left (sq_nonneg _) (by linarith [one_le_pow₀ h₁ (n:=5)] : 1 ≤ 32*q^5)).trans hr)
  have he : q^2 * R^5 ≤ m^7 := by
    rw [show (7:ℕ) = 2+5 by rfl,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ h₀.le (ht.trans hR') _)
      (pow_le_pow_left₀ ht'.le hR' _) (by positivity) (sq_nonneg _)
  have hl : log (m^7) ≤ R^2/8 := by
    rw [Real.log_pow]
    norm_num
    nlinarith
  let g : Long.Scale := ⟨m^7,R,q,hq.trans ht,hq,by nlinarith,he,hl⟩
  let s : Design := ⟨g,m,hR,hf,hr,show log m ≤ R^2/8 by nlinarith,hc⟩
  exact ⟨s,rfl,rfl,rfl⟩

lemma log_dom {β : ℝ} (hb : 0 < β) :
    ∀ᶠ n : ℕ in atTop, 2048*log (n:ℝ) ≤ (n:ℝ)^β := by
  have ht := Long.growing (show 0 < β/2 by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (4096/β))] with n hn
  have hn' := Nat.cast_nonneg (α := ℝ) n
  apply (mul_le_mul_of_nonneg_left (log_le_rpow_div hn' (show 0 < β/2 by positivity))
    (by norm_num : (0:ℝ) ≤ 2048)).trans
  have he : (n:ℝ)^β = ((n:ℝ)^(β/2))^2 := by
    rw [←rpow_mul_natCast hn',show β/2 * ↑(2:ℕ) = β by push_cast;ring]
  rw [he,show 2048*((n:ℝ)^(β/2)/(β/2)) = (4096/β)*(n:ℝ)^(β/2) by ring,sq]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

lemma choose_scale (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Design, (n:ℝ) = s.M ∧ s.T = Long.extent α n ∧
      s.q = (n:ℝ)^(precision α)/2 := by
  have ht := Long.growing (show 0 < α/2 by positivity)
  have hu := Long.growing (precision_pos ha ha')
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually (eventually_ge_atTop moment₁₀),
    hu.eventually (eventually_ge_atTop 200000),log_dom (precision_pos ha ha')] with n hn hm hq hc
  let R := (n:ℝ)^(α/2)
  let q := (n:ℝ)^(precision α)/2
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ho : R^2 = (n:ℝ)^α := by
    unfold R
    rw [←rpow_mul_natCast hn'.le,show α / 2 * ↑(2:ℕ) = α by push_cast;ring]
  have hf : q ≤ R := by
    have hh := Real.rpow_le_rpow_of_exponent_le hn₁
      (show precision α ≤ α/2 from min_le_left _ _)
    change (n:ℝ)^(precision α)/2 ≤ (n:ℝ)^(α/2)
    linarith [show 0 ≤ (n:ℝ)^(precision α) by positivity]
  have hr : 32*q^5*R^2 ≤ n := by
    rw [ho,show 32*q^5 = ((n:ℝ)^(precision α))^5 by unfold q;ring,
      ←rpow_mul_natCast hn'.le,←rpow_add hn']
    apply le_trans _ (Real.rpow_one (n:ℝ)).le
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    push_cast
    linarith [show precision α ≤ (1-α)/5 from min_le_right _ _]
  have hq' : 100000 ≤ q := by unfold q;linarith
  have hc' : 1024*log (n:ℝ) ≤ q := by unfold q;linarith
  obtain ⟨s,h,hT,he⟩ := realize hq' hm hf hr hc'
  exact ⟨s,h,hT.trans (congrArg (· / 8) ho),he⟩

end Gases.RingGas.Maxwell.Dyadic
