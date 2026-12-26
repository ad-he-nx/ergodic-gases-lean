module

public import Gases.AnalyticLog

@[expose] public section
/-! Regularity, convergence and matching for the actual logarithmic factors. -/
noncomputable section
namespace Gases.Approx
open Real Set Filter Topology Pole Surface Trig Grid
open scoped ContDiff
set_option maxHeartbeats 600000
variable {P F G : Scalar} {e t : ℝ} {p : Point} {n : ℕ}

def logarithm (F : Scalar) (x y : ℝ) := (1/2)*log (F x y)
def geoLog (P : Scalar) (t e : ℝ) (n : ℕ) := logarithm (candidate P t e n)
def err (P : Scalar) (t e : ℝ) (n : ℕ) (p : Point) :=
  flat (geoLog P t e n) p - flat (metricLog P t e) p

lemma logarithm_A (P : Scalar) (t e : ℝ) : logarithm (A P t e) = metricLog P t e := by
  funext x y
  rw [logarithm,A,log_exp]; ring

lemma log_ratio (d : Data P t e) : Vanishes (err P t e) := by
  let R : Point → ℝ := fun p => 1/flat (A P t e) p
  have hr : Reg R := contDiff_const.div (A_smooth d) (fun p => (A_pos P t e _ _).ne')
  have hp : torus R := by
    have H := torus_symm (symm_A d)
    exact ⟨fun x y => congrArg (fun z => 1/z) (H.1 x y),
      fun x y => congrArg (fun z => 1/z) (H.2 x y)⟩
  let u := fun n p => R p*(flat (candidate P t e n) p - flat (A P t e) p)
  have hu : ∀ n, Reg (u n) :=
    fun n => hr.mul ((candidate_analytic d n).smooth.sub (A_smooth d))
  have hs : Vanishes u := (candidate_vanishes d).mul
    (fun n => (candidate_analytic d n).smooth.sub (A_smooth d)) hr hp
  have hl := hs.log hu
  intro l ε he
  filter_upwards [hl l ε he,hs [] (1/2) (by norm_num)] with n hn hb
  have eq : err P t e n = fun p => (1/2)*log (1+u n p) := by
    funext p
    have a : 0 < flat (A P t e) p := A_pos _ _ _ _ _
    have b : 0 < 1+u n p := by linarith [(abs_lt.mp (show |u n p| < 1/2 from hb p)).1]
    have H : flat (candidate P t e n) p = flat (A P t e) p * (1+u n p) := by
      unfold u R; field_simp; ring
    change 1/2*log (flat (candidate P t e n) p) - flat (metricLog P t e) p = _
    rw [H,log_mul a.ne' b.ne']
    simp only [flat,A,log_exp]; ring
  have heq (l : List Point) (f : Func) :
      jet l (fun p => (1/2)*f p) = fun p => (1/2)*jet l f p := by
    induction l generalizing f with
    | nil => rfl
    | cons v l ih =>
      have hh : dir v (fun p => (1/2)*f p) = fun p => (1/2)*dir v f p := by
        funext p; unfold dir; rw [deriv_const_mul_field]
      rw [jet,hh,ih,jet]
  rw [eq,heq]
  intro p
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans_lt (hn p)

lemma log_regular (hf : Smooth₂ F) (hp : ∀ x y, 0 < F x y) : Smooth₂ (logarithm F) :=
  contDiff_const.mul (hf.log (fun z => (hp z.1 z.2).ne'))

lemma geoLog_reg (h : Approximant P t e n) : Smooth₂ (geoLog P t e n) :=
  log_regular h.analyticFactor.smooth h.forces.positive

lemma geoLog_exp (h : Approximant P t e n) (x y : ℝ) :
    exp (2*geoLog P t e n x y) = candidate P t e n x y := by
  rw [geoLog,logarithm,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul,
    exp_log (h.forces.positive x y)]

lemma err_reg (d : Data P t e) (h : Approximant P t e n) : Reg (err P t e n) :=
  (geoLog_reg h).sub (log_smooth d)

lemma dlog (hf : Smooth₂ F) (hp : ∀ x y, 0 < F x y) (v : Point) :
    dir v (flat (logarithm F)) = fun p => (1/2)*(dir v (flat F) p / flat F p) := by
  funext p
  have H := (((has_dir (F := flat F) hf v p 0).log
    (show flat F (p + (0:ℝ) • v) ≠ 0 from (hp _ _).ne')).const_mul (1/2)).deriv
  simp only [zero_smul,add_zero] at H
  rw [dir_eq (F := flat F) hf]
  exact H

lemma ddlog (hf : Smooth₂ F) (hp : ∀ x y, 0 < F x y) (v w : Point) (p : Point) :
    dir w (dir v (flat (logarithm F))) p =
      (1/2)*((dir w (dir v (flat F)) p * flat F p -
        dir v (flat F) p * dir w (flat F) p) / (flat F p)^2) := by
  have H := (((has_dir (dir_reg (F := flat F) hf v) w p 0).fun_div
    (has_dir (F := flat F) hf w p 0)
    (show flat F (p + (0:ℝ) • w) ≠ 0 from (hp _ _).ne')).const_mul (1/2)).deriv
  simp only [zero_smul,add_zero] at H
  rw [dlog hf hp,dir_eq (dir_reg (F := flat F) hf v),dir_eq (F := flat F) hf w]
  exact H

lemma dir_second (hf : Smooth₂ F) (v w : Point) (p : Point) :
    dir w (dir v (flat F)) p = fderiv ℝ (fderiv ℝ (flat F)) p w v := by
  rw [dir_eq (dir_reg (F := flat F) hf v),
    show dir v (flat F) = fun z => fderiv ℝ (flat F) z v from funext (dir_eq hf v)]
  exact hessian_apply hf v w p

lemma err_zero (d : Data P t e) (h : Approximant P t e n)
    (hm : Match (flat (candidate P t e n)) (flat (A P t e)) p) :
    err P t e n p = 0 ∧ (∀ v, dir v (err P t e n) p = 0) ∧
    ∀ v w, dir w (dir v (err P t e n)) p = 0 := by
  have hf := h.analyticFactor.smooth
  have hp := h.forces.positive
  have ha := A_smooth d
  have hA := A_pos P t e
  have dv (v : Point) : dir v (flat (candidate P t e n)) p = dir v (flat (A P t e)) p := by
    rw [dir_eq (F := flat (candidate P t e n)) hf,dir_eq (F := flat (A P t e)) ha,hm.2.1]
  have dw (v w : Point) :
      dir w (dir v (flat (candidate P t e n))) p = dir w (dir v (flat (A P t e))) p := by
    rw [dir_second hf,dir_second ha,hm.2.2]
  have he : err P t e n = fun z => flat (logarithm (candidate P t e n)) z -
      flat (logarithm (A P t e)) z := by rw [logarithm_A]; rfl
  have df : Reg (flat (logarithm (candidate P t e n))) := geoLog_reg h
  have dg : Reg (flat (logarithm (A P t e))) := log_regular ha hA
  rw [he]
  refine ⟨?_,?_,?_⟩
  · change 1/2*log (flat (candidate P t e n) p) - 1/2*log (flat (A P t e) p) = 0
    rw [hm.1,sub_self]
  · intro v
    simp only [dir_sub df dg,dlog hf hp,dlog ha hA,dv,hm.1,sub_self]
  intro v w
  simp only [dir_sub df dg,dir_sub (dir_reg df v) (dir_reg dg v),ddlog hf hp,ddlog ha hA,dw,dv,hm.1,sub_self]

end Gases.Approx

