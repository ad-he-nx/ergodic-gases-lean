module

public import Gases.FiberMaps

@[expose] public section
/-! The momentum angle can be recovered uniquely modulo a full turn.
We use the measurable principal argument to construct inverse maps. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Dynamics Relation
open Mechanics (norm2 polar polar_sq)

def phaseArg (m : Point) := Complex.arg ⟨m.1,m.2⟩

lemma phaseArg_meas : Measurable phaseArg := by
  apply Complex.measurable_arg.comp
  have hc : Continuous (fun p : Point => ((p.1:ℂ)+p.2*Complex.I)) := by fun_prop
  convert! hc.measurable using 1
  funext p
  apply Complex.ext <;> simp

lemma recover_polar {r : ℝ} (m : Point) (h : norm2 m = r^2) (hr : 0 < r) :
    polar r (phaseArg m) = m := by
  let z : ℂ := ⟨m.1,m.2⟩
  have hz : ‖z‖ = r := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change √(m.1*m.1 + m.2*m.2) = _
    unfold norm2 at h
    rw [← pow_two,← pow_two,h,sqrt_sq hr.le]
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne hr.ne')
  change (r * cos z.arg,r * sin z.arg) = _
  rw [Complex.cos_arg hn,Complex.sin_arg,hz,mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne']

lemma angle_unique {r s u v : ℝ} (hr : 0 < r) (hs : 0 < s) (h : polar r u = polar s v) :
    (u : AddCircle (2*π)) = (v : AddCircle (2*π)) := by
  have e := congrArg norm2 h
  rw [polar_sq,polar_sq] at e
  have hrs : r = s := by nlinarith
  subst s
  have hc : cos u = cos v := mul_left_cancel₀ hr.ne' (congrArg Prod.fst h)
  have ht : sin u = sin v := mul_left_cancel₀ hr.ne' (congrArg Prod.snd h)
  have hm : cos (u-v) = 1 := by rw [cos_sub,hc,ht,← pow_two,← pow_two,cos_sq_add_sin_sq]
  obtain ⟨n,hn⟩ := (cos_eq_one_iff _).mp hm
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  exact ⟨n,by rw [zsmul_eq_mul,hn]⟩

lemma momentum_angle {F : ℝ → ℝ → ℝ} {k : ℝ} (hk : 0 < k) {p q : State}
    (h : momentum F k p = momentum F k q) :
    (p.2 : AddCircle (2*π)) = (q.2 : AddCircle (2*π)) :=
  angle_unique (div_pos (exp_pos _) hk) (div_pos (exp_pos _) hk) h

end Gases.Surface
