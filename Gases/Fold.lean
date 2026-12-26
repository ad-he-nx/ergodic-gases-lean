module

public import Gases.Models

public import Gases.Curvature
public import Gases.Cone
public import Gases.Escape

@[expose] public section
/-! The geodesic equations on the universal cover restrict to the disk
equations of (8) after folding each Cartesian coordinate. -/
noncomputable section
namespace Gases.Surface
open Set Real Filter Topology Pole
open Cap (Path)

def fold (x : ℝ) := arcsin (sin x)
def sign (x : ℝ) := cos x / |cos x|
def size (e : ℝ) := e^2/4
def offset (e : ℝ) := Cap.radial (size e) 0 - 2
def foldPath (q : Path) : Path where
  x t := fold (q.x t)
  y t := fold (q.y t)
  u t := sign (q.x t) * q.u t
  v t := sign (q.y t) * q.v t

def along (F : ℝ → ℝ → ℝ) (q : Path) (z : ℝ) :=
  gradX F (q.x z) (q.y z) * q.u z + gradY F (q.x z) (q.y z) * q.v z

/-- Unit-speed geodesic equations for exp(2F)(dx²+dy²). -/
structure Geodesic (F : ℝ → ℝ → ℝ) (q : Path) (z : ℝ) : Prop where
  dx : HasDerivAt q.x (q.u z) z
  dy : HasDerivAt q.y (q.v z) z
  du : HasDerivAt q.u (q.w z * gradX F (q.x z) (q.y z) - 2*along F q z * q.u z) z
  dv : HasDerivAt q.v (q.w z * gradY F (q.x z) (q.y z) - 2*along F q z * q.v z) z
  speed : exp (2*F (q.x z) (q.y z)) * q.w z = 1

variable {P F : ℝ → ℝ → ℝ} {e x y t z : ℝ} {q : Path}

lemma size_pos (d : Data P t e) : 0 < size e := div_pos (sq_pos_of_pos d.scale.1) (by norm_num)
lemma fold_d (hx : cos x ≠ 0) : HasDerivAt fold (sign x) x := by
  rw [show fold = localCoord 1 from funext (fun z => by simp [localCoord,fold])]
  simpa only [sign,div_one] using! coord_deriv 1 hx

lemma sign_near (hx : cos x ≠ 0) : ∀ᶠ u in 𝓝 x, sign u = sign x ∧ cos u ≠ 0 := by
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [continuous_cos.continuousAt.eventually (gt_mem_nhds h)] with u hu
    exact ⟨by rw [sign,sign,abs_of_neg h,abs_of_neg hu,div_neg,div_neg,div_self h.ne,div_self hu.ne],hu.ne⟩
  · filter_upwards [continuous_cos.continuousAt.eventually (lt_mem_nhds h)] with u hu
    exact ⟨by rw [sign,sign,abs_of_pos h,abs_of_pos hu,div_self h.ne',div_self hu.ne'],hu.ne'⟩

lemma sign_sq (hx : cos x ≠ 0) : sign x ^2 = 1 := by
  rw [sign,div_pow,sq_abs,div_self (pow_ne_zero 2 hx)]

lemma fold_radius (e x y : ℝ) :
    Cap.coord (size e) (fold x) (fold y) = 4*radius e x y := by
  unfold Cap.coord size fold radius Pole.r2 localCoord
  ring

lemma core_near (d : Data P t e) (hk : 0 ≤ gaussian (metricLog P t e) x y) :
    (fun p : Point => metricLog P t e p.1 p.2) =ᶠ[𝓝 (x,y)]
      (fun p => Cap.disk (size e) (fold p.1) (fold p.2)) := by
  obtain ⟨h,hr⟩ := (curvature_locus d x y).mp hk
  filter_upwards [product_cont.continuousAt.eventually (gt_mem_nhds h),
    (radius_cont e).continuousAt.eventually (gt_mem_nhds (show radius e x y < 1 by linarith))]
    with p hp hp' using exact_core d hp hp'.le

lemma fold_K (d : Data P t e) (hk : 0 ≤ gaussian (metricLog P t e) x y) :
    gaussian (metricLog P t e) x y =
      Cap.K (size e) (offset e) (4*radius e x y) := by
  obtain ⟨h,hr⟩ := (curvature_locus d x y).mp hk
  have H := gaussian_congr (f := metricLog P t e) (g := fun u v => Cap.disk (size e) (fold u) (fold v))
    (core_near d hk)
  have he : gaussian (fun u v => Cap.disk (size e) (fold u) (fold v)) x y =
      gaussian (Cap.disk (size e)) (fold x) (fold y) := by
    have hx := fold_second 1 (left_ne_zero_of_mul h.ne) (fun u => Cap.disk (size e) u (fold y))
    have hy := fold_second 1 (right_ne_zero_of_mul h.ne) (fun v => Cap.disk (size e) (fold x) v)
    simp only [localCoord,div_one,inv_one,one_pow,one_mul] at hx hy
    unfold gaussian lap fold
    unfold fold at hx hy
    rw [hx,hy]
  rw [H,he,Cap.disk_curvature (size_pos d),Cap.radialK_inside (size_pos d)
    (Cap.coord_nn (size_pos d) _ _) (by rw [fold_radius]; linarith),fold_radius]
  rfl

private lemma grad_algebra (s a x σ : ℝ) :
    (-2/(1+s)^2 * (2*x/a)) * σ = -4/(a*(1+s)^2)*x*σ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

private lemma fold_deriv {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (h : f =ᶠ[𝓝 x] fun u => Cap.disk a (fold u) (fold y))
    (hx : cos x ≠ 0) (hs : Cap.coord a (fold x) (fold y) ≤ 1 + a/8) :
    deriv f x = -4 / (a * (1 + Cap.coord a (fold x) (fold y))^2) * fold x * sign x := by
  have H := (Cap.ddisk ha (fold x) (fold y)).comp x (fold_d hx)
  have he : deriv f x = (Cap.radialSlope a (Cap.coord a (fold x) (fold y)) *
      (2*fold x / a)) * sign x := (H.congr_of_eventuallyEq h).deriv
  rw [he,Cap.slope_inner ha hs]
  exact grad_algebra _ _ _ _

private lemma partial_one {a : ℝ} (ha : 0 < a) (hx : cos x ≠ 0)
    (hs : Cap.coord a (fold x) (fold y) ≤ 1 + a/8)
    (H : (fun p : Point => F p.1 p.2) =ᶠ[𝓝 (x,y)]
      (fun p => Cap.disk a (fold p.1) (fold p.2))) :
    deriv (fun u => F u y) x = -4/(a * (1+Cap.coord a (fold x) (fold y))^2) * fold x * sign x := by
  apply fold_deriv ha _ hx hs
  exact H.comp_tendsto (show Tendsto (fun u => (u,y)) (𝓝 x) (𝓝 (x,y)) from
    (continuous_id.prodMk continuous_const).continuousAt)

private lemma partial_two {a : ℝ} (ha : 0 < a) (hy : cos y ≠ 0)
    (hs : Cap.coord a (fold x) (fold y) ≤ 1 + a/8)
    (H : (fun p : Point => F p.1 p.2) =ᶠ[𝓝 (x,y)]
      (fun p => Cap.disk a (fold p.1) (fold p.2))) :
    deriv (fun v => F x v) y = -4/(a * (1+Cap.coord a (fold x) (fold y))^2) * fold y * sign y := by
  rw [Cap.coord_symm] at hs ⊢
  apply fold_deriv ha _ hy hs
  have he := H.comp_tendsto (show Tendsto (fun v => (x,v)) (𝓝 y) (𝓝 (x,y)) from
    (continuous_const.prodMk continuous_id).continuousAt)
  filter_upwards [he] with v hv
  change F x v = Cap.disk a (fold x) (fold v) at hv
  exact hv.trans (Cap.disk_symm a (fold x) (fold v))

lemma fold_grad (d : Data P t e) (hk : 0 ≤ gaussian (metricLog P t e) (q.x z) (q.y z)) :
    gradX (metricLog P t e) (q.x z) (q.y z) =
      (foldPath q).L (size e) z * fold (q.x z) * sign (q.x z) ∧
    gradY (metricLog P t e) (q.x z) (q.y z) =
      (foldPath q).L (size e) z * fold (q.y z) * sign (q.y z) := by
  obtain ⟨neg,hr⟩ := (curvature_locus d (q.x z) (q.y z)).mp hk
  have hs : Cap.coord (size e) (fold (q.x z)) (fold (q.y z)) ≤ 1 + size e/8 := by
    rw [fold_radius]; linarith only [hr,size_pos d]
  have H := core_near d hk
  have hx := partial_one (F := metricLog P t e) (size_pos d) (left_ne_zero_of_mul neg.ne) hs H
  have hy := partial_two (F := metricLog P t e) (size_pos d) (right_ne_zero_of_mul neg.ne) hs H
  simp only [gradX,gradY,Cap.Path.L,Cap.Path.s,foldPath,Cap.coord] at hx hy ⊢
  exact ⟨hx,hy⟩

end Gases.Surface
