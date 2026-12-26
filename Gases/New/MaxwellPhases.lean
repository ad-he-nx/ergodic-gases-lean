module

public import Gases.Models

public import Gases.New.MaxwellMix
public import Gases.New.RingSimultaneous

@[expose] public section
/-! Lipschitz tests on the physical cylinder and the angular averages
associated with symmetric packets. -/
noncomputable section
namespace Gases.RingGas.Maxwell
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {n : ℕ}

structure Probe where
  eval : Particle → ℝ
  lip : ∀ x y, |eval x - eval y| ≤ cost x y
  anchor : eval (0,0) = 0

lemma Probe.bound (F : Probe) (x : Angle) (v : ℝ) : |F.eval (x,v)| ≤ 4+|v| := by
  have H := (F.lip (x,v) (0,0)).trans (cost_bound _ _)
  rw [F.anchor,sub_zero] at H
  simp only [abs_zero,add_zero] at H
  linarith [Real.pi_lt_four]

lemma Probe.cont (F : Probe) : Continuous F.eval := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  apply (F.lip _ _).trans
  simp only [cost,Prod.dist_eq,NNReal.coe_ofNat]
  linarith [le_max_left (dist x.1 y.1) (dist x.2 y.2),le_max_right (dist x.1 y.1) (dist x.2 y.2)]

@[simp] lemma cosine_coe (x : ℝ) : cosine x = cos x :=
  (trig_eq ((AddCircle.equivIco (2*π) 0).symm_apply_apply (x : Angle))).2
lemma cosine_cont : Continuous cosine := by
  apply (QuotientAddGroup.isOpenMap_coe.isQuotientMap
    QuotientAddGroup.continuous_mk QuotientAddGroup.mk_surjective).continuous_iff.mpr
  simpa only [Function.comp_def,cosine_coe] using! Real.continuous_cos
lemma cosine_le (x : Angle) : |cosine x| ≤ 1 := abs_cos_le_one _

lemma ang_i {f : Angle → ℝ} (hc : Continuous f) : Integrable f angular :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma ang_mean {f : Angle → ℝ} {a : ℝ} (h : ∀ x, |f x| ≤ a) :
    |∫ x, f x ∂angular| ≤ a := by
  have H := norm_integral_le_of_norm_le_const (μ := angular) (f := f) (C := a)
    (ae_of_all _ (by simpa using! h))
  simpa using! H

lemma cosine_flip (x : Angle) : cosine (x+(π:Angle)) = -cosine x := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← AddCircle.coe_add,cosine_coe,cosine_coe,Real.cos_add_pi]

lemma cosine_zero : ∫ x, cosine x ∂angular = 0 := by
  have h := integral_add_right_eq_self (μ := angular) cosine (π : Angle)
  simp_rw [cosine_flip,integral_neg] at h
  linarith

lemma cosine_sq : ∫ x, (cosine x)^2 ∂angular = 1/2 := by
  have h := integral_add_right_eq_self (μ := angular) (fun x => (cosine x)^2) ((π/2:ℝ):Angle)
  have he (x : Angle) : (cosine (x+((π/2:ℝ):Angle)))^2 = 1 - (cosine x)^2 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← AddCircle.coe_add,cosine_coe,cosine_coe,Real.cos_add_pi_div_two,neg_sq]
    linarith [sin_sq_add_cos_sq x]
  simp_rw [he] at h
  rw [integral_sub (integrable_const _) (show Integrable (fun x => cosine x ^ 2) angular from ang_i (cosine_cont.pow 2)),integral_const,
    probReal_univ,one_smul] at h
  linarith

def rack (f : Angle → ℝ) (x : Angle) :=
  let p := ((π/4:ℝ):Angle)
  (f (x+p) + f (x-p) + f (-x+p) + f (-x-p))/4

lemma rack_cont {f : Angle → ℝ} (h : Continuous f) : Continuous (rack f) := by
  unfold rack; dsimp; fun_prop

lemma rack_average {f : Angle → ℝ} (hc : Continuous f) :
    ∫ x, rack f x ∂angular = ∫ x, f x ∂angular := by
  unfold rack
  dsimp only
  rw [integral_div]
  repeat rw [integral_add (ang_i (by fun_prop)) (ang_i (by fun_prop))]
  simp only [sub_eq_add_neg]
  rw [integral_neg_eq_self (fun x => f (x+_)),integral_neg_eq_self (fun x => f (x+_))]
  simp only [integral_add_right_eq_self]
  ring

lemma four_le {a b c d B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hc : |c| ≤ B) (hd : |d| ≤ B) : |(a+b+c+d)/4| ≤ B := by
  rw [abs_le] at *
  constructor <;> linarith

lemma rack_diff {f g : Angle → ℝ} {x y : Angle} {B : ℝ}
    (h : ∀ a b, dist a b = dist x y → |f a - g b| ≤ B) :
    |rack f x - rack g y| ≤ B := by
  let p := ((π/4:ℝ):Angle)
  have H := four_le (h (x+p) (y+p) (by simp)) (h (x-p) (y-p) (by simp))
    (h (-x+p) (-y+p) (by simp)) (h (-x-p) (-y-p) (by simp))
  unfold rack
  dsimp only
  unfold p at H
  convert! H using 2
  ring

lemma rack_bound {f : Angle → ℝ} {B : ℝ} (h : ∀ x, |f x| ≤ B) (x : Angle) :
    |rack f x| ≤ B := four_le (h _) (h _) (h _) (h _)

end Gases.RingGas.Maxwell
