module

public import Gases.AnalyticCut

@[expose] public section
/-! Burns–Gerber product inequality for the analytic approximants. The
closed-set gluing lemma applies even at grazing contacts and accumulations. -/
noncomputable section
attribute [local irreducible] Gases.Approx.geoLog
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface Trig Limit
open Cap (Path)
set_option maxHeartbeats 600000
variable {P F : Scalar} {p : Point} {q : Path} {t e ε a b : ℝ} {j : Index} {n : ℕ}

def clear (e : ℝ) (p : Point) := ∀ j, 1+width e ≤ rad e j p

lemma clear_closed (e : ℝ) (g : ∀ τ, Geodesic F q τ) :
    IsClosed {z : ℝ | clear e (locPath q z)} := by
  rw [show {z : ℝ | clear e (locPath q z)} =
    ⋂ j, {z : ℝ | 1+width e ≤ distanceSq e j q z} by ext; simp [clear,distanceSq]]
  exact isClosed_iInter (fun j => isClosed_le continuous_const (distanceSq_cont g e j))

lemma single_crossing (d : Data P t e) (g : ∀ τ, Geodesic F q τ) (hab : a < b)
    (h : ∀ z ∈ Ioo a b, ¬clear e (locPath q z)) :
    ∃ j, ∀ z ∈ Icc a b, zone e j (locPath q z) := by
  have H (z : ℝ) (hz : z ∈ Ioo a b) : ∃ k, zone e k (locPath q z) := by
    obtain ⟨j,hj⟩ := not_forall.mp (h z hz)
    exact ⟨j,(not_le.mp hj).le⟩
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hab
  obtain ⟨j,hj⟩ := H x hx
  have S : Ioo a b ⊆ {z : ℝ | distanceSq e j q z ≤ 1+width e} :=
    fun z hz => one_zone d g isPreconnected_Ioo H hx hj z hz
  have L := closure_minimal S (isClosed_le (distanceSq_cont g e j) continuous_const)
  rw [closure_Ioo hab.ne] at L
  exact ⟨j,fun z hz => L hz⟩

theorem cone (d : Data P t e) (hsize : size e ≤ 1)
    (hA : ∀ᶠ n in atTop, Approximant P t e n) :
    ∀ᶠ n in atTop, ∀ (q : Path) (J D : ℝ → ℝ) (a b : ℝ), a < b →
      (∀ τ, Geodesic (geoLog P t e n) q τ) →
      (∀ τ ∈ Icc a b, BG.Field (curvatureAlong (geoLog P t e n) q) J D τ) →
      outside e (locPath q a) → outside e (locPath q b) → J a * D a ≤ J b * D b := by
  obtain ⟨ε,he,hε,strict⟩ := stable (size_pos d) (width_mem (size_pos d)) (offset e)
  filter_upwards [control d hsize he hA,exterior d hsize hA] with n hn hext q J D a b ab g f l r
  refine BG.glue_closed (Y := fun z => J z * D z) (clear_closed e g)
    ab (fun j => (l j).le) (fun j => (r j).le) ?_ ?_
  · intro x hx
    have H : curvatureAlong (geoLog P t e n) q x < 0 := hext _ hx.2
    exact ⟨_,sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg H.le (sq_nonneg _)).trans
      (sq_nonneg _)),BG.product_deriv (f x hx.1)⟩
  intro x hx y hy hxy gap
  obtain ⟨j,hj⟩ := single_crossing d g hxy gap
  exact full_crossing d hsize hn he hε strict g hxy hj (hx.2 j) (hy.2 j)
    (fun z hz => f z (Icc_subset_Icc hx.1.1 hy.1.2 hz))

end Gases.Approx.Grid

