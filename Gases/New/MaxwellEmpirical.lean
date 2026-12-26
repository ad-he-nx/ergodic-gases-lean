module

public import Gases.New.MaxwellCellCost
public import Gases.New.MaxwellKR
public import Gases.New.MaxwellWaves

@[expose] public section
/-! A common quantitative error for the empirical moments and transport
cost on the prescribed event. No estimate here uses the shear time. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {r ε T : ℝ} {n : ℕ} [NeZero n] {f : Particle → ℝ}

def slack (r : ℝ) : ℝ := 1000/r^21

lemma Reader.read_close (hr : 10 ≤ r) (hM : moment₁₀ ≤ r) (hn : (n:ℝ)=r^80)
    (he : |ε| ≤ 1) (hf : Reader r f)
    (L : Tags (freeLaw ε T) n r) {z : Fin n → Particle} (hz : z ∈ L.good) :
    |(∑ j, f (z j))/(n:ℝ) - ∫ x, f x ∂freeLaw ε T| ≤ slack r := by
  haveI := freeLaw_prob he T
  have hh : 0 < r := by linarith
  have hr' : 1 ≤ r := by linarith
  have hp := size_pos n
  have hi := hf.int he T
  have hu := hf.read_sum hr hi L hz
  have hv := hf.tail hr he T
  have ha := remaining he T hr n
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,
    ← integral_add_compl (core_meas r) hi, mul_add,←sub_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hp]
  apply (add_le_add hu (mul_le_mul_of_nonneg_left hv hp.le)).trans
  have hb : (n:ℝ)*(7*moment₁₀/r^24) ≤ 7*r^57 := by
    rw [hn,show r^80*(7*moment₁₀/r^24)=7*moment₁₀*r^56 by field_simp]
    linarith [mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ r^56)]
  rw [slack,show (n:ℝ)*(2/r^21)=2*r^59 by rw [hn];field_simp,
    show 1000/r^21*n=1000*r^59 by rw [hn];field_simp]
  linarith [pow_le_pow_right₀ hr' (by decide : 51 ≤ 59),
    pow_le_pow_right₀ hr' (by decide : 57 ≤ 59),show 0 ≤ r^59 by positivity]

def assemble (z : Fin n → Particle) : Gas n :=
  MeasurableEquiv.arrowProdEquivProdArrow Angle ℝ (Fin n) z

lemma Tags.transport (hr : 10 ≤ r) (hM : moment₁₀ ≤ r) (hn : (n:ℝ)=r^80)
    (he : |ε| ≤ 1) (L : Tags (freeLaw ε T) n r) {z : Fin n → Particle} (hz : z ∈ L.good) :
    wasserstein (freeLaw ε T) (assemble z) ≤ slack r := by
  haveI := freeLaw_prob he T
  apply (control_law_iff (freeLaw_moment he T)).mp
  intro F
  rw [test,inv_mul_eq_div]
  exact (readProbe hr F).read_close hr hM hn he L hz

lemma Tags.moments (hr : 10 ≤ r) (hM : moment₁₀ ≤ r) (hn : (n:ℝ)=r^80)
    (he : |ε| ≤ 1) (L : Tags (freeLaw ε T) n r) {z : Fin n → Particle} (hz : z ∈ L.good) :
    |avg (assemble z).2| ≤ slack r ∧ |second (assemble z).2 - 1| ≤ slack r := by
  have hm := freeLaw_snd he T
  have h₁ := (readVelocity hr).read_close hr hM hn he L hz
  have h₂ := (readSquare hr).read_close hr hM hn he L hz
  rw [← integral_map (f := fun x : ℝ => x) hm.aemeasurable (by fun_prop),hm.map_eq,
    normal_mean,sub_zero] at h₁
  rw [← integral_map (f := fun x : ℝ => x^2) hm.aemeasurable (by fun_prop),hm.map_eq,
    normal_second] at h₂
  exact ⟨h₁,h₂⟩


lemma read_harmonic (hr : 10 ≤ r) {k : ℝ} (hk : k=1 ∨ k=2) (θ : ℝ) :
    Reader r (fun x => wave k θ x.1) := by
  have hh : 0 < r := by linarith
  have hl (x y : Angle) : |wave k θ x - wave k θ y| ≤ 2*dist x y := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨d,hd,ht⟩ := optimal_difference x (y:Angle)
    have hu : x = ((d+y:ℝ):Angle) := by rw [AddCircle.coe_add,hd,sub_add_cancel]
    rw [←ht,hu,wave_eval _ _ _ hk,wave_eval _ _ _ hk]
    apply (abs_cos_sub_cos_le _ _).trans
    rw [add_sub_add_right_eq_sub,←mul_sub,add_sub_cancel_right,abs_mul]
    exact mul_le_mul_of_nonneg_right (by rcases hk with rfl|rfl <;> norm_num) (abs_nonneg _)
  have hc : LipschitzWith 2 (wave k θ) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq,NNReal.coe_ofNat]
    exact hl x y
  refine ⟨hc.continuous.comp continuous_fst,fun x => ?_,fun i x y hx hy => ?_⟩
  · rw [wave]; linarith [abs_cos_le_one (k*Concentration.arg x.1 + θ),sq_nonneg x.2]
  · apply (hl _ _).trans
    apply (mul_le_mul_of_nonneg_left (region_close hr i hx hy).1 (by norm_num : (0:ℝ)≤2)).trans
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) hr 3]

omit [NeZero n] in
lemma late_bell (hr : 10 ≤ r) (hn : (n:ℝ)=r^80)
    (ht : 4 ≤ T) (hT : log (n:ℝ) / 4 ≤ T) : bell T ≤ slack r := by
  have hh : 0 < r := by linarith
  have ha : log (n:ℝ) = 80*log r := by rw [hn,log_pow];norm_num
  have h : -T^2/2 ≤ -(40*log r) := by nlinarith
  apply (exp_le_exp.mpr h).trans
  rw [exp_neg,show (40:ℝ)=↑(40:ℕ) by norm_num,exp_nat_mul,exp_log hh,slack,←one_div]
  exact div_le_div₀ (by norm_num) (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by linarith : 1 ≤ r) (by decide : 21 ≤ 40))

lemma Tags.coefficients (hr : 10 ≤ r) (hM : moment₁₀ ≤ r) (hn : (n:ℝ)=r^80)
    (he : |ε| ≤ 1) (ht : 4 ≤ T) (hT : log (n:ℝ) / 4 ≤ T)
    (L : Tags (freeLaw ε T) n r) {z : Fin n → Particle} (hz : z ∈ L.good)
    {k : ℝ} (hk : k=1 ∨ k=2) (θ : ℝ) :
    |mode (lift (assemble z).1) k θ| ≤ 2*slack r := by
  have hl := (read_harmonic hr hk θ).read_close hr hM hn he L hz
  rw [freeLaw_harmonic he T k θ hk] at hl
  have hb := late_bell hr hn ht hT
  have hc : 0 ≤ bell T := (exp_pos _).le
  have h : |if k=1 then ε/2 * bell T * cos θ else 0| ≤ slack r := by
    split
    · rw [abs_mul,abs_mul,abs_div,abs_of_nonneg hc]
      refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans ?_
      exact (mul_le_of_le_one_left hc (by rw [abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)).trans hb
    · rw [abs_zero];exact hc.trans hb
  rw [mode,inv_mul_eq_div]
  change |(∑ j, wave k θ (z j).1)/(n:ℝ)| ≤ _
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2,(abs_le.mp h).1,(abs_le.mp h).2]

end Gases.RingGas.Maxwell
