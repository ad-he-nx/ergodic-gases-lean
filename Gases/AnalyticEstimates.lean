module

public import Gases.AnalyticChart

@[expose] public section
/-! Scale-sensitive C³ estimates near the two circles. These remain useful at
arbitrarily small crossing angles, unlike a uniform C² error alone. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface Trig
open scoped ContDiff
set_option maxHeartbeats 600000
variable {e t ε : ℝ} {p : Point} {P F G : Scalar} {j : Index} {n : ℕ}

lemma dir_x (hf : Smooth₂ F) (p : Point) :
    dir (axis true) (flat F) p = gradX F p.1 p.2 := by
  rw [dir_eq (F := flat F) hf]
  exact (congrFun (differential_X hf) p).symm

lemma dir_y (hf : Smooth₂ F) (p : Point) :
    dir (axis false) (flat F) p = gradY F p.1 p.2 := by
  rw [dir_eq (F := flat F) hf]
  exact (congrFun (differential_Y hf) p).symm

def trace (f : Func) (p : Point) :=
  dir (axis true) (dir (axis true) f) p + dir (axis false) (dir (axis false) f) p

lemma trace_lap (hf : Smooth₂ F) (p : Point) : trace (flat F) p = lap F p.1 p.2 := by
  rw [trace,show dir (axis true) (flat F) = flat (gradX F) from funext (dir_x hf),
    show dir (axis false) (flat F) = flat (gradY F) from funext (dir_y hf),
    dir_x (smooth_X hf),dir_y (smooth_Y hf)]
  rfl

lemma trace_sub (hf : Smooth₂ F) (hg : Smooth₂ G) (p : Point) :
    trace (fun z => flat F z - flat G z) p = lap F p.1 p.2 - lap G p.1 p.2 := by
  rw [← trace_lap hf,← trace_lap hg]
  have h : Reg (flat F) := hf
  have g : Reg (flat G) := hg
  simp only [trace,dir_sub h g,dir_sub (dir_reg h _) (dir_reg g _)]
  ring

lemma trace_small (u : ℕ → Func) (h : Vanishes u) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, |trace (u n) p| < ε := by
  filter_upwards [h [axis true,axis true] (ε/2) (by positivity),
    h [axis false,axis false] (ε/2) (by positivity)] with n a b
  intro p
  apply lt_of_le_of_lt (abs_add_le _ _)
  exact (add_lt_add (a p) (b p)).trans_eq (by ring)

structure ErrorControl (P : Scalar) (t e : ℝ) (n : ℕ) (ε : ℝ) : Prop where
  properties : Approximant P t e n
  value : ∀ j p, zone e j p → |err P t e n p| ≤ ε*|rad e j p - 1|^3
  horizontal : ∀ j p, zone e j p →
    |gradX (geoLog P t e n) p.1 p.2 - gradX (metricLog P t e) p.1 p.2| ≤ ε*|rad e j p - 1|^2
  vertical : ∀ j p, zone e j p →
    |gradY (geoLog P t e n) p.1 p.2 - gradY (metricLog P t e) p.1 p.2| ≤ ε*|rad e j p - 1|^2
  laplacian : ∀ j p, zone e j p →
    |lap (geoLog P t e n) p.1 p.2 - lap (metricLog P t e) p.1 p.2| ≤ ε*|rad e j p - 1|
  global : ∀ p : Point, |lap (geoLog P t e n) p.1 p.2 - lap (metricLog P t e) p.1 p.2| < ε

lemma err_on_edge (d : Data P t e) (h : Approximant P t e n) (hr : r j p = size e) :
    err P t e n p = 0 ∧ (∀ v, dir v (err P t e n) p = 0) ∧
    ∀ v w, dir w (dir v (err P t e n)) p = 0 := by
  have hs : rad e j p = 1 := by rw [rad,hr,div_self (size_pos d).ne']
  have hc := zone_fold d (show rad e j p < 2 by linarith)
  exact err_zero d h (h.matching p hc.1 (by linarith [hc.2])).2

theorem control (d : Data P t e) (hsize : size e ≤ 1) (he : 0 < ε)
    (hA : ∀ᶠ n in atTop, Approximant P t e n) :
    ∀ᶠ n in atTop, ErrorControl P t e n ε := by
  have hs := log_ratio d
  filter_upwards [hA,vanishing_third hs (by positivity : 0 < ε/8),
    trace_small _ hs he] with n h hn hg
  have hf : Reg (flat (geoLog P t e n)) := geoLog_reg h
  have ha : Reg (flat (metricLog P t e)) := log_smooth d
  have near (j : Index) (p : Point) :
      |err P t e n p| ≤ 8*(ε/8)*|r j p/size e-1|^3 ∧
      (∀ i, |dir (axis i) (err P t e n) p| ≤ 4*(ε/8)*|r j p/size e-1|^2) ∧
      ∀ i k, |dir (axis k) (dir (axis i) (err P t e n)) p| ≤ 2*(ε/8)*|r j p/size e-1| := by
    obtain ⟨b,hb,hp⟩ := project (size_pos d) hsize j p
    have H := taylor (err_reg d h) (by positivity : 0 < ε/8) hn (err_on_edge d h hb) hp
    exact H
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · intro j p _
    exact (near j p).1.trans_eq (by unfold rad; ring)
  · intro j p _
    have H := (near j p).2.1 true
    change |dir (axis true) (fun z => flat (geoLog P t e n) z - flat (metricLog P t e) z) p| ≤ _ at H
    simp only [dir_sub hf ha,dir_x (geoLog_reg h),dir_x (log_smooth d)] at H
    exact H.trans (by unfold rad; linarith [show 0 ≤ ε * |r j p/size e-1|^2 by positivity])
  · intro j p _
    have H := (near j p).2.1 false
    change |dir (axis false) (fun z => flat (geoLog P t e n) z - flat (metricLog P t e) z) p| ≤ _ at H
    simp only [dir_sub hf ha,dir_y (geoLog_reg h),dir_y (log_smooth d)] at H
    exact H.trans (by unfold rad; linarith [show 0 ≤ ε * |r j p/size e-1|^2 by positivity])
  · intro j p _
    rw [← trace_sub (geoLog_reg h) (log_smooth d)]
    change |trace (err P t e n) p| ≤ _
    have ht := (near j p).2.2
    exact (abs_add_le _ _).trans ((add_le_add (ht true true) (ht false false)).trans
      (by unfold rad; linarith [show 0 ≤ ε * |r j p/size e-1| by positivity]))
  intro p
  rw [← trace_sub (geoLog_reg h) (log_smooth d)]
  exact hg p

end Gases.Approx.Grid

