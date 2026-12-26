module

public import Gases.AnalyticOutside

@[expose] public section
/-! No bi-infinite geodesic can be confined to the enlarged disks
unless it runs along one of the original cap circles. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface Trig
open Cap (Path)
set_option maxHeartbeats 600000
attribute [local irreducible] geoLog
variable {P F : Scalar} {p : Point} {q : Path} {t e ε : ℝ} {j : Index} {n : ℕ}

def distanceSq (e : ℝ) (j : Index) (q : Path) (v : ℝ) := rad e j (locPath q v)

lemma distanceSq_cont (g : ∀ τ, Geodesic F q τ) (e : ℝ) (j : Index) :
    Continuous (distanceSq e j q) :=
  continuous_iff_continuousAt.mpr (fun x => (radial_deriv (g x) j (size e)).continuousAt)

lemma one_zone (d : Data P t e) (g : ∀ τ, Geodesic F q τ)
    {I : Set ℝ} (hi : IsPreconnected I)
    (h : ∀ τ ∈ I, ∃ k, zone e k (locPath q τ))
    {x : ℝ} (hx : x ∈ I) (hj : zone e j (locPath q x)) :
    ∀ τ ∈ I, zone e j (locPath q τ) := by
  have aux (τ : ℝ) (hτ : τ ∈ I) (hh : distanceSq e j q τ < 2) :
      zone e j (locPath q τ) := by
    obtain ⟨k,hk⟩ := h τ hτ
    have H := zone_fold d (show rad e k (locPath q τ) < 2 by linarith [zone_le hk])
    unfold zone
    rw [← (zone_fold d (j := j) (p := locPath q τ) hh).2,H.2]
    exact hk
  intro τ hτ
  refine aux τ hτ (lt_of_not_ge ?_)
  intro ht
  obtain ⟨y,hy,he⟩ := hi.intermediate_value hx hτ (distanceSq_cont g e j).continuousOn
    (show (7:ℝ)/4 ∈ Icc _ _ from ⟨(zone_le hj).trans (by norm_num),by linarith⟩)
  have hy' := zone_le (aux y hy (by linarith))
  change distanceSq e j q y ≤ 3/2 at hy'
  linarith

lemma zone_bound (d : Data P t e) (u : ErrorControl P t e n ε) (he : 0 < ε)
    (hε : ε ≤ 1/100) (h : zone e j p) :
    geoLog P t e n p.1 p.2 ≤ offset e + 3 := by
  have H := (abs_le.mp (u.value j p h)).2.trans (mul_le_of_le_one_right he.le
    (pow_le_one₀ (abs_nonneg _) (zone_dist (size_pos d) h)))
  change geoLog P t e n p.1 p.2 - metricLog P t e p.1 p.2 ≤ ε at H
  rw [zone_value d h,Cap.phi] at H
  have hs := rad_nn (size_pos d) j p
  have hb : 2/(1+rad e j p) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith only [H,hb,hε]

private lemma step_bound {A L C M u v X : ℝ} (hs : 0 < A) (hu : u < v)
    (hl : L ≤ C) (hb : |X| ≤ 2) (H' : 2 * exp (-2*L) * M * (v-u) = X*A) :
    |M| *(v-u) ≤ A * exp (2*C) := by
  have hl' : 0 < exp (2*L) := exp_pos _
  have hm := congrArg abs H'
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (sub_pos.mpr hu),abs_of_pos (exp_pos _),
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_pos hs,neg_mul,exp_neg] at hm
  have hh : 2*|M| *(v-u) = |X| * A * exp (2*L) := by
    rw [← hm]
    field_simp
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right hb hs.le)
    (exp_le_exp.mpr (by linarith : 2*L ≤ 2*(C))) hl'.le (by positivity)
  linarith only [hh,h₁]

lemma radial_step (d : Data P t e) (h : ErrorControl P t e n ε) (he : 0 < ε)
    (hε : ε ≤ 1/100) (g : ∀ τ, Geodesic (geoLog P t e n) q τ)
    (inside : ∀ τ, zone e j (locPath q τ)) {u v : ℝ} (hu : u < v) :
    ∃ c ∈ Ioo u v, |momentum (geoLog P t e n) j q c| * (v-u) ≤
      size e * exp (2*(offset e+3)) := by
  obtain ⟨c,hc,H⟩ := BG.slope hu (fun τ _ => radial_deriv (g τ) j (size e))
  have hs := size_pos d
  let L := geoLog P t e n (q.x c) (q.y c)
  let M := momentum (geoLog P t e n) j q c
  have H' : 2 * exp (-2*L) * M * (v-u) =
      (distanceSq e j q v - distanceSq e j q u)*size e :=
    (div_eq_div_iff hs.ne' (sub_pos.mpr hu).ne').mp H
  have hb : |distanceSq e j q v - distanceSq e j q u| ≤ 2 := by
    unfold distanceSq
    exact abs_le.mpr ⟨by linarith only [rad_nn hs j (locPath q v),zone_le (inside u)],
      by linarith only [rad_nn hs j (locPath q u),zone_le (inside v)]⟩
  have hl := zone_bound (p := locPath q c) (j := j) d h he hε (inside c)
  exact ⟨c,hc,step_bound (M := M) (L := L) hs hu hl hb H'⟩

lemma trapped (d : Data P t e) (hu : size e ≤ 1)
    (h : ErrorControl P t e n ε) (he : 0 < ε) (hε : ε ≤ 1/100)
    (g : ∀ τ, Geodesic (geoLog P t e n) q τ)
    (inside : ∀ τ, zone e j (locPath q τ)) :
    ∀ τ, rad e j (locPath q τ) = 1 := by
  let M := momentum (geoLog P t e n) j q
  let B := size e * exp (2*(offset e+3))
  have hB : 0 < B := mul_pos (size_pos d) (exp_pos _)
  have mono : Monotone M := monotone_of_hasDerivAt_nonneg
    (fun x => momentum_deriv (geoLog_reg h.properties) (g x) j)
    (fun x => le_trans (by positivity) (drift_range d hu h hε (inside x)).1)
  have zero : ∀ τ, M τ = 0 := by
    intro τ
    by_contra ht
    let r := 2*B/|M τ|
    have pr : 0 < r := div_pos (by positivity) (abs_pos.mpr ht)
    have aux (c : ℝ) (hc : |M τ| ≤ |M c|) (hb : |M c| * r ≤ B) : False := by
      have hh : |M τ| * r = 2*B := mul_div_cancel₀ _ (abs_pos.mpr ht).ne'
      linarith only [hh,hb,hB,mul_le_mul_of_nonneg_right hc pr.le]
    rcases lt_or_gt_of_ne ht with neg|pos
    · obtain ⟨c,hc,H⟩ := radial_step d h he hε g inside (show τ-r < τ from sub_lt_self _ pr)
      rw [show τ-(τ-r) = r by ring] at H
      apply aux c _ H
      rw [abs_of_neg neg]
      exact (neg_le_neg (mono hc.2.le)).trans (neg_le_abs _)
    obtain ⟨c,hc,H⟩ := radial_step d h he hε g inside (show τ < τ+r from lt_add_of_pos_right _ pr)
    rw [show τ+r-τ = r by ring] at H
    apply aux c _ H
    rw [abs_of_pos pos]
    exact (mono hc.1.le).trans (le_abs_self _)
  intro τ
  have hd := momentum_deriv (geoLog_reg h.properties) (g τ) j
  rw [show momentum (geoLog P t e n) j q = fun _ => 0 from funext zero] at hd
  have eq := hd.unique (hasDerivAt_const _ _)
  have H := (drift_range d hu h hε (inside τ)).1.trans_eq eq
  by_contra ht
  exact H.not_gt (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht)) (by norm_num))

theorem visits (d : Data P t e) (hsize : size e ≤ 1)
    (hA : ∀ᶠ n in atTop, Approximant P t e n) :
    ∀ᶠ n in atTop, ∀ q : Path, (∀ τ, Geodesic (geoLog P t e n) q τ) →
      (∀ j, rad e j (locPath q 0) ≠ 1) → ∃ τ, outside e (locPath q τ) := by
  filter_upwards [control d hsize (by norm_num : (0:ℝ) < 1/100) hA] with n hn q g start
  by_contra! h
  have H (τ : ℝ) : ∃ k, zone e k (locPath q τ) := by
    simpa [outside,zone] using! h τ
  obtain ⟨j,hj⟩ := H 0
  have h' := one_zone d g isPreconnected_univ (fun τ _ => H τ) (mem_univ _) hj
  exact start j (trapped d hsize hn (by norm_num) le_rfl g (fun τ => h' τ (mem_univ _)) 0)

end Gases.Approx.Grid

