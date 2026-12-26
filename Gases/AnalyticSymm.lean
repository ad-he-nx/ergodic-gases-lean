module

public import Gases.Models

public import Gases.Construction
public import Gases.Stability

@[expose] public section
/-! Symmetric errors and the two reflection estimates. The constants in
the derivative bounds are normalized by the interval length. -/
noncomputable section
namespace Gases.Approx
open Real Set Filter Topology Pole Surface
open scoped ContDiff
set_option maxHeartbeats 600000

def rot (F : Scalar) (x y : ℝ) := F (x+y) (x-y)
def H (x y : ℝ) := weight (cos x) (cos y)
def change (E : Scalar) (x y : ℝ) := H x y * E x y
def pure (F : Scalar) (x y : ℝ) := deriv (deriv (fun z => F z y)) x

structure Symmetric (F : Scalar) : Prop where
  even : ∀ x y, F (-x) y = F x y
  swap : ∀ x y, F x y = F y x
  shift : ∀ x y, F (x+π) (y+π) = F x y

structure Small (E : Scalar) (δ : ℝ) : Prop extends Symmetric E where
  smooth : Smooth₂ E
  value : ∀ x y, |E x y| ≤ δ
  direct : ∀ x y, |pure E x y| ≤ 2/π*δ
  rotated : ∀ x y, |pure (rot E) x y| ≤ 2/π*δ

variable {F G E : Scalar} {δ x y : ℝ}
namespace Symmetric
lemma even₂ (h : Symmetric F) (x y : ℝ) : F x (-y) = F x y := by
  rw [h.swap,h.even,h.swap]

lemma period (h : Symmetric F) (x y : ℝ) : F (x+2*π) y = F x y := by
  rw [show x+2*π = (x+π)+π by ring,← h.even₂ (x+π+π) y,
    show -y = -(y+π)+π by ring,h.shift,h.even₂,h.shift]

lemma turn (h : Symmetric F) (x y : ℝ) : F (π-x) (π-y) = F x y := by
  rw [show π-x = -x+π by ring,show π-y = -y+π by ring,h.shift,h.even,h.even₂]

lemma rot_even₂ (h : Symmetric F) (x y : ℝ) : rot F x (-y) = rot F x y := by
  rw [rot,rot,sub_neg_eq_add,← sub_eq_add_neg,h.swap]

lemma rot_swap (h : Symmetric F) (x y : ℝ) : rot F x y = rot F y x := by
  rw [rot,rot,add_comm x y,show x-y = -(y-x) by ring,h.even₂]

lemma rot_even (h : Symmetric F) (x y : ℝ) : rot F (-x) y = rot F x y := by
  rw [h.rot_swap,h.rot_even₂,h.rot_swap]

lemma rot_period (h : Symmetric F) (x y : ℝ) : rot F (x+π) y = rot F x y := by
  rw [rot,rot,show x+π+y = x+y+π by ring,show x+π-y = x-y+π by ring,h.shift]

lemma mul (h : Symmetric F) (g : Symmetric G) : Symmetric (fun x y => F x y*G x y) :=
  ⟨fun x y => by rw [h.even,g.even], fun x y => by rw [h.swap x y,g.swap x y],
    fun x y => by rw [h.shift,g.shift]⟩
lemma add (h : Symmetric F) (g : Symmetric G) : Symmetric (fun x y => F x y+G x y) :=
  ⟨fun x y => by rw [h.even,g.even], fun x y => by rw [h.swap x y,g.swap x y],
    fun x y => by rw [h.shift,g.shift]⟩
lemma neg (h : Symmetric F) : Symmetric (fun x y => -F x y) :=
  ⟨fun x y => by rw [h.even],fun x y => by rw [h.swap x y],fun x y => by rw [h.shift]⟩
lemma sub (h : Symmetric F) (g : Symmetric G) : Symmetric (fun x y => F x y-G x y) :=
  h.add g.neg

end Symmetric

lemma H_symm : Symmetric H := by
  constructor <;> intro x y <;> simp [H,weight,cos_add_pi] <;> ring

lemma H_smooth : Smooth₂ H := by unfold Smooth₂ H weight; fun_prop

lemma rot_smooth (h : Smooth₂ F) : Smooth₂ (rot F) := by
  have H : ContDiff ℝ ∞ (fun p : Point => (p.1+p.2,p.1-p.2)) := by fun_prop
  exact h.comp H

lemma slice_smooth (h : Smooth₂ F) (y : ℝ) : ContDiff ℝ ∞ (fun x => F x y) :=
  h.comp (show ContDiff ℝ ∞ (fun x : ℝ => (x,y)) from contDiff_id.prodMk contDiff_const)

lemma d_slice (h : Smooth₂ F) (x y : ℝ) : DifferentiableAt ℝ (fun z => F z y) x :=
  (slice_smooth h y).differentiable (by simp) _

lemma slope_bound {f : ℝ → ℝ} {a b k : ℝ} (hab : a < b) (hf : ContDiff ℝ ∞ f)
    (h : ∀ z, |deriv (deriv f) z| ≤ k) :
    |deriv f b - deriv f a| ≤ k*(b-a) := by
  have df : Differentiable ℝ (deriv f) := by
    intro z
    have H : ContDiffAt ℝ 2 f z := (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    exact (H.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv f) z).differentiableAt one_ne_zero
  obtain ⟨z,_,e⟩ := BG.slope hab (fun t _ => (df t).hasDerivAt)
  have he := h z
  rw [e,abs_div,abs_of_pos (sub_pos.mpr hab)] at he
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp he

lemma at_axis {f : ℝ → ℝ} {b : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ z, |deriv (deriv f) z| ≤ 2/π*δ)
    (left : deriv f 0 = 0) (right : deriv f b = 0)
    (hx : x ∈ Ioo (0:ℝ) b) :
    |deriv f x| ≤ δ*(2/π*x) ∧ |deriv f x| ≤ δ*(2/π*(b-x)) := by
  have h₁ := slope_bound hx.1 hf h
  have h₂ := slope_bound hx.2 hf h
  rw [left,sub_zero,sub_zero] at h₁
  rw [right,zero_sub,abs_neg] at h₂
  exact ⟨h₁.trans_eq (by ring),h₂.trans_eq (by ring)⟩

lemma direct_small (s : Small E δ) (hd : 0 ≤ δ) (hx : x ∈ Ioo (0:ℝ) π) (y : ℝ) :
    |deriv (fun z => E z y) x| ≤ δ*sin x := by
  have l := at_reflection (d_slice s.smooth 0 y)
    (fun z => by simp [s.even])
  have r := at_reflection (d_slice s.smooth π y)
    (fun z => by rw [show 2*π-z = -z+2*π by ring,s.period,s.even])
  obtain ⟨a,b⟩ := at_axis (slice_smooth s.smooth y) (fun z => s.direct z y) l r hx
  rcases le_or_gt x (π/2) with h|h
  · exact a.trans (mul_le_mul_of_nonneg_left (mul_le_sin hx.1.le h) hd)
  rw [← sin_pi_sub x]
  exact b.trans (mul_le_mul_of_nonneg_left (mul_le_sin (sub_nonneg.mpr hx.2.le) (by linarith)) hd)

lemma rotated_small (s : Small E δ) (hd : 0 ≤ δ) (hx : x ∈ Ioo (0:ℝ) (π/2)) (y : ℝ) :
    |deriv (fun z => rot E z y) x| ≤ δ*sin (2*x) := by
  have hf := rot_smooth s.smooth
  obtain ⟨l,r,_⟩ := square_zeros (fun z => d_slice hf z y)
    (fun z => s.rot_even z y) (fun z => s.rot_period z y)
  obtain ⟨a,b⟩ := at_axis (slice_smooth hf y) (fun z => s.rotated z y) l r hx
  rcases le_or_gt (2*x) (π/2) with h|h
  · have a' : 2/π*x ≤ 2/π*(2*x) :=
      mul_le_mul_of_nonneg_left (by linarith [hx.1]) (by positivity)
    exact a.trans (mul_le_mul_of_nonneg_left (a'.trans (mul_le_sin (by linarith [hx.1]) h)) hd)
  have a' : 2/π*(π/2-x) ≤ 2/π*(π-2*x) :=
    mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
  rw [← sin_pi_sub (2*x)]
  exact b.trans (mul_le_mul_of_nonneg_left
    (a'.trans (mul_le_sin (by linarith [hx.2]) (by linarith))) hd)

end Gases.Approx
