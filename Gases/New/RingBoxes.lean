module

public import Gases.New.RingShell
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
/-! Explicit bounds on the probabilities of small phase boxes under the
radially normalized shell law. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Metric Filter
open scoped ENNReal

variable {n : ℕ} {a κ : ℝ}

def arc (x a : ℝ) : Set Angle := (fun t : ℝ => (t : Angle)) '' ball x a

lemma arc_open (x a : ℝ) : IsOpen (arc x a) :=
  (show IsOpenMap (fun x : ℝ => (x : Angle)) from QuotientAddGroup.isOpenMap_coe)
    _ isOpen_ball

lemma arc_measure (x : ℝ) (ha : a ≤ 1) :
    (AddCircle.haarAddCircle : Measure Angle) (arc x a) = ENNReal.ofReal (a/π) := by
  let I := Ioc (x-π) (x-π + 2*π)
  have hI : ball x a ⊆ I := by
    intro t ht
    rw [mem_ball,Real.dist_eq,abs_lt] at ht
    exact ⟨by linarith [ht.1,pi_gt_three], by linarith [ht.2,pi_gt_three]⟩
  have he : (fun t : ℝ => (t : Angle)) ⁻¹' arc x a ∩ I = ball x a := by
    ext t
    constructor
    · rintro ⟨⟨y,hy,hy'⟩,ht⟩
      have h := congrArg (AddCircle.equivIoc (2*π) (x-π)) hy'
      rw [AddCircle.equivIoc_coe_eq (hI hy),AddCircle.equivIoc_coe_eq ht] at h
      rwa [← show y = t from congrArg Subtype.val h]
    · intro ht; exact ⟨⟨t,ht,rfl⟩,hI ht⟩
  have h := AddCircle.add_projection_respects_measure (2*π) (x-π) (arc_open x a).measurableSet
  change volume (arc x a) = volume ((fun t : ℝ => (t : Angle)) ⁻¹' arc x a ∩ I) at h
  rw [he,Real.volume_ball,AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply,smul_eq_mul] at h
  have hp := Real.pi_pos
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < 2*π)).ne' ENNReal.ofReal_ne_top).mp
  rw [h,← ENNReal.ofReal_mul (by positivity),show 2*π*(a/π) = 2*a by field_simp]

def arcs (x : Vec n) (a : ℝ) := Set.univ.pi (fun i => arc (x i) a)

lemma arcs_meas (x : Vec n) (a : ℝ) : MeasurableSet (arcs x a) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => (arc_open _ _).measurableSet

lemma arcs_measure (x : Vec n) (ha : 0 < a) (ha' : a ≤ 1) :
    uniform n (arcs x a) = ENNReal.ofReal ((a/π)^n) := by
  rw [uniform,arcs,Measure.pi_pi,ENNReal.ofReal_pow (by positivity)]
  simp [arc_measure _ ha']

lemma arcs_lifts {x : Vec n} {y : Positions n} (h : y ∈ arcs x a) :
    ∃ z, wrap z = y ∧ ∀ i, |z i-x i| < a := by
  have he (i : Fin n) : ∃ t, t ∈ ball (x i) a ∧ (t : Angle) = y i := h i trivial
  choose z hz ht using he
  exact ⟨z,funext ht,fun i => by simpa [mem_ball,Real.dist_eq] using! hz i⟩

lemma cover_pos_box (p : State n) (a : ℝ) :
    cover '' ball p a ⊆ Prod.fst ⁻¹' arcs p.1 a := by
  rintro _ ⟨q,hq,rfl⟩ i _
  refine ⟨q.1 i,?_,rfl⟩
  rw [mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff] at hq
  rw [mem_ball,Real.dist_eq]
  exact (abs_coord (q.1-p.1) i).trans_lt hq.1

variable [NeZero n]

lemma weight_bounds (hn : 3 ≤ n) (hk : Small κ) (x : Positions n) :
    ENNReal.ofReal (((1:ℝ)/2)^n) ≤ weight κ x ∧ weight κ x ≤ ENNReal.ofReal ((2:ℝ)^n) := by
  have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 0 ≤ ((n:ℝ)-3)/2 := by linarith
  have he' : ((n:ℝ)-3)/2 ≤ n := by linarith
  obtain ⟨hl,hu⟩ := available_bound hk (lift x)
  constructor
  · apply ENNReal.ofReal_le_ofReal
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he').trans
      (Real.rpow_le_rpow (by norm_num) (by linarith [hk.2]) he)
  · apply ENNReal.ofReal_le_ofReal
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (available_pos hk _).le (show available κ (lift x) ≤ 2 by
      linarith [hk.2]) he).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he')

lemma pos_measure_bounds (hn : 3 ≤ n) (hk : Small κ) {A : Set (Positions n)} (hA : MeasurableSet A) :
    ENNReal.ofReal (((1:ℝ)/4)^n) * uniform n A ≤ positionsLaw κ n A ∧
    positionsLaw κ n A ≤ ENNReal.ofReal ((4:ℝ)^n) * uniform n A := by
  let l := ENNReal.ofReal (((1:ℝ)/2)^n)
  let u := ENNReal.ofReal ((2:ℝ)^n)
  have h {B : Set (Positions n)} (hm : MeasurableSet B) :
      l * uniform n B ≤ massPos κ n B ∧ massPos κ n B ≤ u * uniform n B := by
    rw [massPos,withDensity_apply _ hm, ← setLIntegral_const,← setLIntegral_const]
    exact ⟨lintegral_mono fun x => (weight_bounds hn hk x).1,
      lintegral_mono fun x => (weight_bounds hn hk x).2⟩
  have h₀ := h MeasurableSet.univ
  rw [measure_univ,mul_one,mul_one] at h₀
  have el : u⁻¹ * l = ENNReal.ofReal (((1:ℝ)/4)^n) := by
    unfold u l
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← inv_pow,←mul_pow]
    norm_num
  have eu : l⁻¹ * u = ENNReal.ofReal ((4:ℝ)^n) := by
    unfold u l
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← inv_pow,←mul_pow]
    norm_num
  rw [positionsLaw,Measure.smul_apply,smul_eq_mul,← el,← eu,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul' (ENNReal.inv_le_inv.mpr h₀.2) (h hA).1,
    mul_le_mul' (ENNReal.inv_le_inv.mpr h₀.1) (h hA).2⟩

lemma arcs_bounds (hn : 3 ≤ n) (hk : Small κ) (x : Vec n) (ha : 0 < a) (ha' : a ≤ 1) :
    ENNReal.ofReal ((a/16)^n) ≤ positionsLaw κ n (arcs x a) ∧
    positionsLaw κ n (arcs x a) ≤ ENNReal.ofReal ((2*a)^n) := by
  obtain ⟨hl,hu⟩ := pos_measure_bounds hn hk (arcs_meas x a)
  rw [arcs_measure x ha ha',← ENNReal.ofReal_mul (by positivity),← mul_pow] at hl hu
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ n)) hl
    rw [← mul_div_assoc,le_div_iff₀ pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left pi_lt_four.le ha.le]
  · refine hu.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ n))
    rw [← mul_div_assoc,div_le_iff₀ pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left pi_gt_three.le ha.le]

lemma shell_upper (hn : 3 ≤ n) (hk : Small κ) (p : State n) (ha : 0 < a) (ha' : a ≤ 1) :
    shellLaw κ n (cover '' ball p a) ≤ ENNReal.ofReal ((2*a)^n) := by
  apply (measure_mono (cover_pos_box p a)).trans
  rw [← Measure.map_apply measurable_fst (arcs_meas p.1 a),shell_marginal]
  exact (arcs_bounds hn hk p.1 ha ha').2

end Gases.RingGas
