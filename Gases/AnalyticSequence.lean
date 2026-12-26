module

public import Gases.AnalyticDirectional
public import Gases.AnalyticMatching

@[expose] public section
/-! A sequence of symmetric analytic quotient functions and reconstructed
conformal factors, with simultaneous uniform convergence of derivatives. -/
noncomputable section
namespace Gases.Approx
open Real Set Filter Topology Pole Surface Trig Grid
open scoped ContDiff
set_option maxHeartbeats 600000
variable {P F G : Scalar} {e t δ : ℝ}

def flat (F : Scalar) (p : Point) := F p.1 p.2
def smoothRest (P : Scalar) (t e : ℝ) (n : ℕ) (x y : ℝ) :=
  average (flat (rest P t e)) n (x,y)

def quotient (P : Scalar) (t e : ℝ) (n : ℕ) :=
  interpolate P t e (smoothRest P t e n)

def candidate (P : Scalar) (t e : ℝ) (n : ℕ) :=
  rebuild t (quotient P t e n)

lemma smoothRest_analytic (d : Data P t e) (n : ℕ) : Analytic₂ (smoothRest P t e n) :=
  average_analytic (rest_smooth d).continuous (torus_symm (rest_symm d)) n

lemma smoothRest_symm (d : Data P t e) (n : ℕ) : Symmetric (smoothRest P t e n) :=
  average_symm (rest_smooth d) (rest_symm d) n

lemma quotient_analytic (d : Data P t e) (n : ℕ) : Analytic₂ (quotient P t e n) :=
  interpolate_analytic d (smoothRest_analytic d n)

lemma quotient_symm (d : Data P t e) (n : ℕ) : Symmetric (quotient P t e n) :=
  interpolate_symm d (smoothRest_symm d n)

lemma candidate_analytic (d : Data P t e) (n : ℕ) : Analytic₂ (candidate P t e n) :=
  rebuild_analytic d.param (quotient_analytic d n)

lemma quotient_vanishes (d : Data P t e) :
    Vanishes (fun n p => flat (quotient P t e n) p - flat (extend P t e) p) := by
  have H := vanishes_average (rest_smooth d) (torus_symm (rest_symm d))
  have V := H.mul (fun n => (smoothRest_analytic d n).smooth.sub (rest_smooth d))
    (window_analytic d).smooth (torus_symm (window_symm e))
  simp only [flat,quotient,interpolate,add_sub_cancel_left]
  exact V

lemma candidate_vanishes (d : Data P t e) :
    Vanishes (fun n p => flat (candidate P t e n) p - flat (A P t e) p) := by
  have V := (quotient_vanishes d).mul
    (fun n => (quotient_analytic d n).smooth.sub (extend_smooth d)) H_smooth (torus_symm H_symm)
  simp only [flat,candidate,rebuild_eq d,perturb,add_sub_cancel_left]
  exact V

/-- A word of length m in the two Cartesian derivatives. -/
def letters {m : ℕ} (w : Fin m → Bool) : List Point :=
  List.ofFn (fun i => if w i then ((1:ℝ),(0:ℝ)) else (0,1))

/-- Uniform Cᵏ closeness in the Cartesian coordinates of the universal cover.
All 2^m ordered mixed derivatives are included for each m ≤ k. -/
def Close (k : ℕ) (δ : ℝ) (F G : Scalar) :=
  ∀ (m : Fin (k+1)) (w : Fin m.val → Bool) (p : Point),
    |jet (letters w) (flat F) p - jet (letters w) (flat G) p| < δ

lemma close_of_vanishes {U : ℕ → Scalar} (hu : ∀ n, Smooth₂ (U n)) (hg : Smooth₂ G)
    (h : Vanishes (fun n p => flat (U n) p - flat G p)) (k : ℕ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, Close k δ (U n) G := by
  unfold Close
  apply eventually_all.mpr; intro m
  apply eventually_all.mpr; intro w
  filter_upwards [h (letters w) δ hd] with n hn
  rw [jet_sub (F := flat (U n)) (G := flat G) (hu n) hg] at hn
  exact hn

lemma close_quotient (d : Data P t e) (k : ℕ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, Close k δ (quotient P t e n) (extend P t e) :=
  close_of_vanishes (fun n => (quotient_analytic d n).smooth) (extend_smooth d)
    (quotient_vanishes d) k hd

lemma close_candidate (d : Data P t e) (k : ℕ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, Close k δ (candidate P t e n) (A P t e) :=
  close_of_vanishes (fun n => (candidate_analytic d n).smooth) (A_smooth d)
    (candidate_vanishes d) k hd

lemma pure_eq (F : Scalar) (x y : ℝ) :
    pure F x y = jet [(1,0),(1,0)] (flat F) (x,y) := by
  have h (G : Func) (u : ℝ) :
      dir (1,0) G (u,y) = deriv (fun z => G (z,y)) u := by
    rw [dir]
    simp only [show ∀ s : ℝ, (u,y) + s • ((1,0) : Point) = (u+s,y) by intro s; ext <;> simp]
    rw [deriv_comp_const_add (fun z => G (z,y)),add_zero]
  simp only [pure,jet,h,flat]

lemma rot_pure_eq (F : Scalar) (x y : ℝ) :
    pure (rot F) x y = jet [(1,1),(1,1)] (flat F) (x+y,x-y) := by
  have h (G : Func) (u : ℝ) : dir (1,1) G (u+y,u-y) =
      deriv (fun z => G (z+y,z-y)) u := by
    rw [dir]
    have eq (s : ℝ) : (u+y,u-y) + s • ((1,1) : Point) = (u+s+y,u+s-y) := by
      ext <;> simp <;> ring
    simp_rw [eq]
    rw [deriv_comp_const_add (fun z => G (z+y,z-y)),add_zero]
  simp only [pure,rot,jet,h,flat]

lemma small_quotient (d : Data P t e) (hd : 0 < δ) :
    ∀ᶠ n in atTop, Small (fun x y => quotient P t e n x y - extend P t e x y) δ := by
  have h := quotient_vanishes d
  have he : 0 < 2/π*δ := by positivity
  filter_upwards [h [] δ hd,h [(1,0),(1,0)] _ he,h [(1,1),(1,1)] _ he]
    with n hn hd' hr
  refine ⟨(quotient_symm d n).sub (extend_symm d),
    (quotient_analytic d n).smooth.sub (extend_smooth d),fun x y => (hn (x,y)).le,?_,?_⟩
  · intro x y; rw [pure_eq]; exact (hd' (x,y)).le
  intro x y; rw [rot_pure_eq]; exact (hr (x+y,x-y)).le

end Gases.Approx

