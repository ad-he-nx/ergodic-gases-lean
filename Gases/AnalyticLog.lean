module

public import Gases.AnalyticConstruction
public import Gases.Hessian

@[expose] public section
/-! The logarithmic conformal factor, the variable in the geodesic equation.
Every fixed directional derivative of its error tends uniformly to zero. -/
noncomputable section
namespace Gases.Approx.Trig
open Real Set Filter Topology Pole Surface
open scoped ContDiff
set_option maxHeartbeats 600000
variable {U V : ℕ → Func} {F G : Func}

lemma Vanishes.dir_inv (h : Vanishes U) (v : Point) :
    Vanishes (fun n => dir v (U n)) := fun l => h (v::l)

lemma Vanishes.add (h : Vanishes U) (g : Vanishes V) (hu : ∀ n, Reg (U n)) (hv : ∀ n, Reg (V n)) :
    Vanishes (fun n p => U n p + V n p) := by
  intro l ε he
  filter_upwards [h l (ε/2) (by positivity),g l (ε/2) (by positivity)] with n a b
  intro p
  rw [jet_add (hu n) (hv n)]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [a p,b p])

lemma Vanishes.sub (h : Vanishes U) (g : Vanishes V) (hu : ∀ n, Reg (U n)) (hv : ∀ n, Reg (V n)) :
    Vanishes (fun n p => U n p - V n p) := by
  intro l ε he
  filter_upwards [h l (ε/2) (by positivity),g l (ε/2) (by positivity)] with n a b
  intro p
  rw [jet_sub (hu n) (hv n)]
  exact lt_of_le_of_lt (abs_sub _ _) (by linarith [a p,b p])

lemma Vanishes.prod (h : Vanishes U) (g : Vanishes V) (hu : ∀ n, Reg (U n)) (hv : ∀ n, Reg (V n)) :
    Vanishes (fun n p => U n p * V n p) := by
  intro l
  induction l generalizing U V with
  | nil =>
    intro ε he
    filter_upwards [h [] ε he,g [] 1 one_pos] with n a b
    intro p
    change |U n p * V n p| < ε
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (b p).le).trans_lt (a p)
  | cons v l ih =>
    intro ε he
    have hu' := fun n => dir_reg (hu n) v
    have hv' := fun n => dir_reg (hv n) v
    filter_upwards [ih h (g.dir_inv v) hu hv' (ε/2) (by positivity),
      ih g (h.dir_inv v) hv hu' (ε/2) (by positivity)] with n a b
    intro p
    rw [jet,dir_mul (hu n) (hv n),jet_add ((hu n).mul (hv' n)) ((hv n).mul (hu' n))]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [a p,b p])

lemma quotient_dir (h : Reg F) (g : Reg G) (hg : ∀ p, |G p| < 1/2) (v : Point) :
    dir v (fun p => F p / (1 + G p)) =
    fun p => (dir v F p + dir v F p * G p - F p * dir v G p) / (1 + (G p + G p + G p * G p)) := by
  funext p
  have H := (has_dir h v p 0).fun_div ((has_dir g v p 0).const_add 1)
    (show 1 + G (p+(0:ℝ) • v) ≠ 0 by simp; linarith [(abs_lt.mp (hg p)).1])
  simp only [zero_smul,add_zero] at H
  rw [dir_eq h,dir_eq g,dir,H.deriv]
  ring

lemma Vanishes.div (h : Vanishes U) (g : Vanishes V) (hu : ∀ n, Reg (U n)) (hv : ∀ n, Reg (V n)) :
    Vanishes (fun n p => U n p / (1+V n p)) := by
  intro l
  induction l generalizing U V with
  | nil =>
    intro ε he
    filter_upwards [h [] (ε/2) (by positivity),g [] (1/2) (by norm_num)] with n a b
    intro p
    have hv' : |V n p| < 1/2 := b p
    have hp : (1:ℝ)/2 < 1 + V n p := by linarith [(abs_lt.mp hv').1]
    change |U n p / (1+V n p)| < ε
    rw [abs_div,abs_of_pos (show 0 < 1+V n p by linarith),div_lt_iff₀ (by linarith)]
    linarith [show |U n p| < ε/2 from a p,mul_lt_mul_of_pos_left hp he]
  | cons v l ih =>
    intro ε he
    have hu' := fun n => dir_reg (hu n) v
    have hv' := fun n => dir_reg (hv n) v
    have d := h.dir_inv v
    have A := (d.add (d.prod g hu' hv) hu' (fun n => (hu' n).mul (hv n))).sub
      (h.prod (g.dir_inv v) hu hv') (fun n => (hu' n).add ((hu' n).mul (hv n)))
      (fun n => (hu n).mul (hv' n))
    have B := (g.add g hv hv).add (g.prod g hv hv) (fun n => (hv n).add (hv n))
      (fun n => (hv n).mul (hv n))
    have C := ih A B
      (fun n => ((hu' n).add ((hu' n).mul (hv n))).sub ((hu n).mul (hv' n)))
      (fun n => ((hv n).add (hv n)).add ((hv n).mul (hv n))) ε he
    filter_upwards [C,g [] (1/2) (by norm_num)] with n a b
    rw [jet,quotient_dir (hu n) (hv n) b]
    exact a

lemma log_dir (g : Reg G) (hg : ∀ p, |G p| < 1/2) (v : Point) :
    dir v (fun p => log (1+G p)) = fun p => dir v G p / (1+G p) := by
  funext p
  have H := ((has_dir g v p 0).const_add 1).log
    (show 1 + G (p+(0:ℝ) • v) ≠ 0 by simp; linarith [(abs_lt.mp (hg p)).1])
  simp only [zero_smul,add_zero] at H
  rw [dir_eq g,dir,H.deriv]

lemma Vanishes.log (g : Vanishes V) (hv : ∀ n, Reg (V n)) :
    Vanishes (fun n p => Real.log (1+V n p)) := by
  intro l ε he
  cases l with
  | nil =>
    have H : ∀ᶠ u in 𝓝 (0:ℝ), |Real.log (1+u)| < ε := by
      have c : ContinuousAt (fun u : ℝ => |Real.log (1+u)|) 0 :=
        ((continuousAt_const.add continuousAt_id).log (by simp)).abs
      exact c.eventually (gt_mem_nhds (by simpa using! he))
    obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp H
    filter_upwards [g [] δ hd] with n a
    intro p
    exact hδ (show V n p ∈ Metric.ball 0 δ by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]; exact a p)
  | cons v l =>
    filter_upwards [(g.dir_inv v).div g (fun n => dir_reg (hv n) v) hv l ε he,
      g [] (1/2) (by norm_num)] with n a b
    rw [jet,log_dir (hv n) b]
    exact a

end Gases.Approx.Trig

