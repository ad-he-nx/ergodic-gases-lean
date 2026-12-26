module

public import Gases.AnalyticMomentum
public import Gases.AnalyticEstimates

@[expose] public section
/-! Scale-sensitive bounds on the reduced geodesic system throughout the
enlarged disks. No rotational symmetry of the approximating metric is used. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface Trig
open Cap (Path)
set_option maxHeartbeats 600000
variable {P F : Scalar} {p : Point} {q : Path} {t e ε : ℝ} {j : Index} {n : ℕ}

lemma drift_original (d : Data P t e) (h : zone e j p) :
    drift (metricLog P t e) j p = Cap.h (rad e j p) := by
  obtain ⟨hx,hy⟩ := zone_gradient d h
  have ha := size_pos d
  have hs := rad_nn ha j p
  have H : size e * rad e j p = (p.1-cx j)^2+(p.2-cy j)^2 :=
    mul_div_cancel₀ _ ha.ne'
  rw [drift,hx,hy,Cap.h]
  have hm : 0 < 1+rad e j p := by positivity
  field_simp
  linear_combination 4 * H

lemma short (hu : size e ≤ 1) (ha : 0 < size e) (h : zone e j p) :
    |p.1-cx j| ≤ 2 ∧ |p.2-cy j| ≤ 2 := by
  have H := (div_le_iff₀ ha).mp (zone_le h)
  unfold r at H
  exact ⟨by nlinarith [sq_abs (p.1-cx j),sq_nonneg (p.2-cy j)],
    by nlinarith [sq_abs (p.2-cy j),sq_nonneg (p.1-cx j)]⟩

lemma drift_estimate (d : Data P t e) (hu : size e ≤ 1)
    (u : ErrorControl P t e n ε) (h : zone e j p) :
    |drift (geoLog P t e n) j p - Cap.h (rad e j p)| ≤ 4*ε*(rad e j p - 1)^2 := by
  obtain ⟨a,b⟩ := short hu (size_pos d) h
  have h₁ := mul_le_mul (u.horizontal j p h) a (abs_nonneg _)
    ((abs_nonneg _).trans (u.horizontal j p h))
  have h₂ := mul_le_mul (u.vertical j p h) b (abs_nonneg _)
    ((abs_nonneg _).trans (u.vertical j p h))
  rw [← abs_mul,sq_abs] at h₁ h₂
  rw [← drift_original d h,drift,drift]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).1],
    by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩

lemma drift_range (d : Data P t e) (hu : size e ≤ 1)
    (u : ErrorControl P t e n ε) (he : ε ≤ 1/100)
    (h : zone e j p) :
    (rad e j p - 1)^2/10 ≤ drift (geoLog P t e n) j p ∧
    drift (geoLog P t e n) j p ≤ 2*(rad e j p - 1)^2 := by
  let s := rad e j p
  have hs : 0 ≤ s := rad_nn (size_pos d) j p
  have hm : s ≤ 3/2 := zone_le h
  have h₁ : (s-1)^2*(4/25) ≤ Cap.h s := by
    rw [Cap.h,show 1-s = -(s-1) by ring,div_pow,neg_sq,le_div_iff₀ (by positivity),mul_assoc]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  have h₂ : Cap.h s ≤ (s-1)^2 := by
    rw [Cap.h,show 1-s = -(s-1) by ring,div_pow,neg_sq,div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
  have hh := abs_le.mp (drift_estimate d hu u h)
  dsimp [s] at h₁ h₂ ⊢
  constructor <;> linarith [hh.1,hh.2,mul_le_mul_of_nonneg_right he (sq_nonneg (s-1)),sq_nonneg (s-1)]

lemma lap_estimate (d : Data P t e) (u : ErrorControl P t e n ε) (h : zone e j p) :
    |lap (geoLog P t e n) p.1 p.2 -
      8*(rad e j p - 1)/(size e*(1+rad e j p)^3)| ≤ ε*|rad e j p-1| := by
  have H := u.laplacian j p h
  rw [zone_lap d h,show -8*(1-rad e j p) = 8*(rad e j p-1) by ring] at H
  exact H

lemma zone_sign (d : Data P t e) (hu : size e ≤ 1)
    (u : ErrorControl P t e n ε) (he : ε ≤ 1/100) (h : zone e j p) :
    (0 < gaussian (geoLog P t e n) p.1 p.2 ↔ rad e j p < 1) ∧
    (0 ≤ gaussian (geoLog P t e n) p.1 p.2 ↔ rad e j p ≤ 1) := by
  have ha := size_pos d
  have hs := rad_nn ha j p
  have hp := zone_le h
  have hb : (1:ℝ)/4 ≤ 8/(size e*(1+rad e j p)^3) := by
    rw [le_div_iff₀ (by positivity)]
    have hb' := pow_le_pow_left₀ (show 0 ≤ 1+rad e j p by positivity)
      (by linarith : 1+rad e j p ≤ 3) 3
    linarith [mul_le_mul hu hb' (by positivity) zero_le_one]
  have hr := lap_estimate d u h
  rw [mul_div_right_comm] at hr
  have hg := exp_pos (-2*geoLog P t e n p.1 p.2)
  have h₁ (z : ℝ) : exp (-2*geoLog P t e n p.1 p.2) * z < 0 ↔ z < 0 := by
    simpa using! (show _ * z < _ * (0:ℝ) ↔ z < 0 from mul_lt_mul_iff_right₀ hg)
  have h₂ (z : ℝ) : exp (-2*geoLog P t e n p.1 p.2) * z ≤ 0 ↔ z ≤ 0 := by
    simpa using! (show _ * z ≤ _ * (0:ℝ) ↔ z ≤ 0 from mul_le_mul_iff_right₀ hg)
  rw [gaussian,neg_mul,neg_pos,neg_nonneg,h₁,h₂]
  have hh := mul_le_mul_of_nonneg_right he (abs_nonneg (rad e j p - 1))
  have hl := mul_le_mul_of_nonneg_right hb (abs_nonneg (rad e j p - 1))
  rcases lt_trichotomy 1 (rad e j p) with hl'|eq|hl'
  · rw [abs_of_nonneg (sub_nonneg.mpr hl'.le)] at hr hh hl
    constructor <;> constructor <;> intro H <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2]
  · rw [← eq,sub_self,mul_zero,sub_zero,abs_zero,mul_zero] at hr
    rw [← eq,abs_nonpos_iff.mp hr]; simp
  rw [abs_of_neg (sub_neg.mpr hl')] at hr hh hl
  constructor <;> constructor <;> intro H <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2]

end Gases.Approx.Grid

