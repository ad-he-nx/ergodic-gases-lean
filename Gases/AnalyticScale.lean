module

public import Gases.AnalyticDrift
public import Gases.AnalyticTrial

@[expose] public section
/-! Conversion from Cartesian estimates to the scale of a single crossing. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface Trig Limit
open Cap (Path)
set_option maxHeartbeats 600000
variable {P F : Scalar} {p : Point} {q : Path} {t e ε δ w : ℝ} {j : Index} {n : ℕ}

lemma width_mem (ha : 0 < size e) : width e ∈ Ioc (0:ℝ) 1 :=
  ⟨width_pos ha,(min_le_left _ _).trans (by norm_num)⟩

lemma scaled_metric (d : Data P t e) (u : ErrorControl P t e n ε) (he : 0 < ε)
    (h : zone e j p) (hw : rad e j p = 1+δ*w) :
    |geoLog P t e n p.1 p.2 - profile (offset e) δ w| ≤ ε := by
  have H := u.value j p h
  change |geoLog P t e n p.1 p.2 - metricLog P t e p.1 p.2| ≤ _ at H
  rw [profile,← hw,← zone_value d h]
  exact H.trans (mul_le_of_le_one_right he.le
    (pow_le_one₀ (abs_nonneg _) (zone_dist (size_pos d) h)))

lemma scaled_drift (d : Data P t e) (hu : size e ≤ 1) (u : ErrorControl P t e n ε)
    (he : 0 < ε) (hε : ε ≤ 1/100) (h : zone e j p)
    (hδ : 0 < δ) (hw : rad e j p = 1+δ*w) (hw' : |w| ≤ 1) :
    |drift (geoLog P t e n) j p / δ^2 - rate δ w| ≤ 4*ε ∧
    w^2/10 ≤ drift (geoLog P t e n) j p / δ^2 ∧
    drift (geoLog P t e n) j p / δ^2 ≤ 2*w^2 := by
  have hp := sq_pos_of_pos hδ
  have H := drift_estimate d hu u h
  obtain ⟨h₁,h₂⟩ := drift_range d hu u hε h
  rw [hw,add_sub_cancel_left,mul_pow] at H h₁ h₂
  have hr : Cap.h (1+δ*w) = rate δ w * δ^2 := by
    rw [Cap.h,rate,show 1-(1+δ*w) = -(δ*w) by ring,div_pow,neg_sq,mul_pow]
    ring
  rw [hr] at H
  rw [div_sub' hp.ne',mul_comm (δ^2) (rate δ w),abs_div,abs_of_pos hp,div_le_iff₀ hp,le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨H.trans (by
    have H' := pow_le_one₀ (abs_nonneg _) hw' (n := 2)
    rw [sq_abs] at H'
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le H') (by positivity)),
    by linarith,by linarith⟩

lemma scaled_curvature (d : Data P t e) (u : ErrorControl P t e n ε) (he : 0 < ε)
    (h : zone e j p) (hδ : 0 < δ) (hw : rad e j p = 1+δ*w) (hw' : |w| ≤ 1) :
    |-lap (geoLog P t e n) p.1 p.2 / δ - signedK (size e) δ w| ≤ ε := by
  have H := lap_estimate d u h
  rw [hw,add_sub_cancel_left,abs_mul,abs_of_pos hδ] at H
  rw [div_sub' hδ.ne',mul_comm δ (signedK _ _ _),abs_div,abs_of_pos hδ,div_le_iff₀ hδ]
  rw [signedK,show -lap (geoLog P t e n) p.1 p.2 -
      (-8*w/(size e*(1+(1+δ*w))^3))*δ =
      -(lap (geoLog P t e n) p.1 p.2 - 8*(δ*w)/(size e*(1+(1+δ*w))^3)) by ring,abs_neg]
  exact H.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ.le hw') he.le)

end Gases.Approx.Grid

