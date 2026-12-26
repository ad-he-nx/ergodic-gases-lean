module

public import Gases.AnalyticMargins
public import Gases.AnalyticSymm

@[expose] public section
/-! Section 5.1. Both force statements and positivity for the global metric
are stable under symmetric errors in the extended quotient. -/
noncomputable section
namespace Gases.Approx
open Real Set Filter Topology Pole Surface
open scoped ContDiff
set_option maxHeartbeats 600000

variable {P B E : Scalar} {δ e t x y b c m : ℝ}

def wallModel (B : Scalar) (x y : ℝ) := -B x y - W x - W y
def squareModel (B : Scalar) (x y : ℝ) := -rot B x y
def perturb (P : Scalar) (t e : ℝ) (E : Scalar) (x y : ℝ) := A P t e x y + change E x y

structure Forces (B : Scalar) : Prop where
  positive : ∀ x y, 0 < B x y
  symmetric : Symmetric B
  interval : IntervalProperties (wallModel B)
  square : SquareProperties (squareModel B)

lemma interval_of (h : Symmetric B) (hf : Smooth₂ B) (diag : ∀ x, wallModel B x x = 0)
    (first : ∀ x y, 0 < x → x < y → y < π → 0 < deriv (fun z => wallModel B z y) x) :
    IntervalProperties (wallModel B) := by
  have sw (x y : ℝ) : wallModel B x y = wallModel B y x := by
    unfold wallModel; rw [h.swap]; ring
  have turn (x y : ℝ) : wallModel B (π-x) (π-y) = wallModel B x y := by
    unfold wallModel; rw [h.turn]; simp [W,Gases.d,cos_pi_sub]
  have second (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y < π) :
      deriv (fun z => wallModel B x z) y < 0 := by
    have H := first (π-y) (π-x) (by linarith) (by linarith) (by linarith)
    have eq : (fun z => wallModel B x z) = fun z => wallModel B (π-z) (π-x) := by
      funext z; rw [turn,sw]
    rw [eq,deriv_comp_const_sub (fun z => wallModel B z (π-x))]
    exact neg_lt_zero.mpr H
  refine ⟨wall_smooth,wall_decreases,wall_increases,?_,sw,diag,
    fun x y a b c => ⟨first x y a b c,second x y a b c⟩,?_⟩
  · exact (hf.neg.sub (wall_smooth.comp contDiff_fst)).sub (wall_smooth.comp contDiff_snd)
  intro x y hy hyx hx
  rw [show (fun z => wallModel B z y) = fun z => wallModel B y z from funext (fun z => sw z y),
      show (fun z => wallModel B x z) = fun z => wallModel B z x from funext (fun z => sw x z)]
  exact ⟨second y x hy hyx hx,first y x hy hyx hx⟩

lemma square_of (h : Symmetric B) (hf : Smooth₂ B)
    (first : ∀ z ∈ Ioo (0:ℝ) (π/2), ∀ w ∈ Icc (0:ℝ) (π/2),
      deriv (fun u => squareModel B u w) z < 0) : SquareProperties (squareModel B) := by
  have sm : Smooth₂ (squareModel B) := (rot_smooth hf).neg
  have sw (x y : ℝ) : squareModel B x y = squareModel B y x := congrArg Neg.neg (h.rot_swap x y)
  have ex (x y : ℝ) : squareModel B (-x) y = squareModel B x y := congrArg Neg.neg (h.rot_even x y)
  have ey (x y : ℝ) : squareModel B x (-y) = squareModel B x y := congrArg Neg.neg (h.rot_even₂ x y)
  have px (x y : ℝ) : squareModel B (x+π) y = squareModel B x y := congrArg Neg.neg (h.rot_period x y)
  have zero (w : ℝ) : axisZero (fun z => squareModel B z w) :=
    square_zeros (fun z => d_slice sm z w) (fun z => ex z w) (fun z => px z w)
  have force (z w : ℝ) (hz : 0 < |z|) (hz' : |z| < π/2) (hw : |w| ≤ π/2) :
      0 < -z * deriv (fun u => squareModel B u w) z := by
    have en : (fun u => squareModel B u w) = (fun u => squareModel B u |w|) := by
      funext u; rcases le_total 0 w with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,ey]
    rw [en]
    have hd := first |z| ⟨hz,hz'⟩ |w| ⟨abs_nonneg _,hw⟩
    rcases lt_or_gt_of_ne (abs_pos.mp hz) with neg|pos
    · rw [abs_of_neg neg] at hd
      have eq : (fun u => squareModel B u |w|) = fun u => squareModel B (-u) |w| :=
        funext (fun u => (ex u _).symm)
      rw [eq,deriv_comp_neg (fun u => squareModel B u |w|)]
      exact mul_pos (neg_pos.mpr neg) (neg_pos.mpr hd)
    · rw [abs_of_pos pos] at hd
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr pos) hd
  refine ⟨sm,fun z w => by rw [ex,ey],px,fun z w => by rw [sw,px,sw],force,?_,zero,?_⟩
  · intro z w a b c
    rw [show (fun v => squareModel B z v) = fun v => squareModel B v z from funext (fun v => sw z v)]
    exact force w z a b c
  · intro z
    rw [show (fun w => squareModel B z w) = fun w => squareModel B w z from funext (fun w => sw z w)]
    exact zero z

lemma symm_A (d : Data P t e) : Symmetric (A P t e) :=
  ⟨reflect d,swap d,translate d⟩

lemma perturb_symm (d : Data P t e) (s : Symmetric E) : Symmetric (perturb P t e E) :=
  (symm_A d).add (H_symm.mul s)

lemma perturb_smooth (d : Data P t e) (s : Smooth₂ E) : Smooth₂ (perturb P t e E) :=
  (A_smooth d).add (H_smooth.mul s)

lemma perturb_diagonal (d : Data P t e) (E : Scalar) (x : ℝ) :
    wallModel (perturb P t e E) x x = 0 := by
  simp [wallModel,perturb,change,H,weight]
  exact Surface.V_diagonal d x

lemma perturb_positive (hb : 0 < b) (low : ∀ x y, b ≤ A P t e x y)
    (s : Small E δ) (hδ : δ ≤ b/32) (x y : ℝ) :
    0 < perturb P t e E x y := by
  have hw : |cos x - cos y| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [cos_le_one x,cos_le_one y,neg_one_le_cos x,neg_one_le_cos y]
  have hm : |change E x y| ≤ 2^4 * δ := by
    unfold change H weight
    rw [abs_mul,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw 4) (s.value x y) (abs_nonneg _) (by norm_num)
  unfold perturb
  linarith only [low x y,hb,hδ,(abs_le.mp hm).1]

lemma perturb_interval (d : Data P t e) (s : Small E δ) (hd : 0 ≤ δ) (hδ : δ ≤ 1/20000) :
    IntervalProperties (wallModel (perturb P t e E)) := by
  refine interval_of (perturb_symm d s.toSymmetric) (perturb_smooth d s.smooth)
    (perturb_diagonal d E) ?_
  intro x y hx hxy hy
  have hs := sin_pos_of_pos_of_lt_pi hx (hxy.trans hy)
  have hc := sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hx.le hy.le hxy)
  have hw : cos x - cos y ≤ 2 := by linarith [cos_le_one x,neg_one_le_cos y]
  have he : |deriv (fun z => E z y) x| ≤ sin x/20000 :=
    (direct_small s hd ⟨hx,hxy.trans hy⟩ y).trans
      ((mul_le_mul_of_nonneg_right hδ hs.le).trans_eq (by ring))
  have bound := perturb_bound hc hw hs ((s.value x y).trans hδ) he
  have dh := (((hasDerivAt_cos x).sub_const (cos y)).fun_pow 4).fun_mul
    (d_slice s.smooth x y).hasDerivAt
  have eq : (fun z => wallModel (perturb P t e E) z y) =
      fun z => V P t e z y - (cos z - cos y)^4 * E z y := by
    funext z; unfold wallModel perturb V change H weight; ring
  rw [eq]
  erw [((d_slice (V_smooth d) x y).hasDerivAt.sub dh).deriv]
  norm_num
  linarith only [bound,interval_margin d hx hxy hy]


lemma rot_H (x y : ℝ) : rot H x y = 16*sin x^4*sin y^4 := by
  rw [rot,H,weight,cos_add,cos_sub]; ring

lemma deriv_rot_H (x y : ℝ) : HasDerivAt (fun z => rot H z y)
    (32*sin (2*x)*sin x^2*sin y^4) x := by
  simp only [rot_H]
  convert! ((((hasDerivAt_sin x).fun_pow 4).const_mul 16).mul_const (sin y^4)) using 1
  rw [sin_two_mul]; ring

lemma rot_bound (x y : ℝ) : |rot H x y| ≤ 16 := by
  have b (z : ℝ) : |sin z|^4 ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
  rw [rot_H,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<16)]
  exact (mul_le_of_le_one_right (by positivity) (b y)).trans
    (mul_le_of_le_one_right (by norm_num) (b x))

lemma deriv_rot_bound (hx : x ∈ Ioo (0:ℝ) (π/2)) (y : ℝ) :
    |32*sin (2*x)*sin x^2*sin y^4| ≤ 32*sin (2*x) := by
  have hs := sin_pos_of_pos_of_lt_pi (by linarith [hx.1] : 0 < 2*x) (by linarith [hx.2])
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos (by positivity : 0 < 32*sin (2*x))]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)))

lemma perturb_square (d : Data P t e) (s : Small E δ) (hd : 0 ≤ δ)
    (hc : 0 < c) (hδ : δ ≤ c / 96)
    (margin : ∀ z ∈ Ioo (0:ℝ) (π/2), ∀ w ∈ Icc (0:ℝ) (π/2),
        c * sin (2*z) ≤ -deriv (fun u => U P t e u w) z) :
    SquareProperties (squareModel (perturb P t e E)) := by
  refine square_of (perturb_symm d s.toSymmetric) (perturb_smooth d s.smooth) ?_
  intro z hz w hw
  have hs := sin_pos_of_pos_of_lt_pi (by linarith [hz.1] : 0 < 2*z) (by linarith [hz.2])
  have error₁ : -(32*sin (2*z)*δ) ≤ (32*sin (2*z)*sin z^2*sin w^4)*rot E z w := by
    refine (abs_le.mp ?_).1
    rw [abs_mul]
    exact mul_le_mul (deriv_rot_bound hz w) (s.value _ _) (abs_nonneg _) (by positivity)
  have error₂ : -(16*(δ*sin (2*z))) ≤ rot H z w * deriv (fun u => rot E u w) z := by
    refine (abs_le.mp ?_).1
    rw [abs_mul]
    exact mul_le_mul (rot_bound z w) (rotated_small s hd hz w) (abs_nonneg _) (by norm_num)
  have dh := (deriv_rot_H z w).fun_mul (d_slice (rot_smooth s.smooth) z w).hasDerivAt
  have eq : (fun u => squareModel (perturb P t e E) u w) =
      fun u => U P t e u w - rot H u w * rot E u w := by
    funext u; unfold squareModel perturb U rot change; ring
  rw [eq]
  erw [((d_slice (U_smooth d) z w).hasDerivAt.sub dh).deriv]
  linarith only [error₁,error₂,margin z hz w hw,mul_pos hc hs,mul_le_mul_of_nonneg_right hδ hs.le]

/-- Uniform force stability, including both endpoints of the parameter interval. -/
theorem stability (d : Data P t e) (hm : 0 < m) (md : TieMargin P m) :
    ∃ δ > 0, ∀ E, Small E δ → Forces (perturb P t e E) := by
  obtain ⟨b,hb,minA⟩ := lower_factor d
  obtain ⟨c,hc,margin⟩ := square_margin d hm md
  let δ := min (b/32) (min (1/20000) (c/96))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro E s
  exact ⟨perturb_positive hb minA s (min_le_left _ _),perturb_symm d s.toSymmetric,
    perturb_interval d s hd.le ((min_le_right _ _).trans (min_le_left _ _)),
    perturb_square d s hd.le hc ((min_le_right _ _).trans (min_le_right _ _)) margin⟩

end Gases.Approx

