module

public import Mathlib.Tactic.LinearCombination
public import Gases.Annulus
public import Gases.Square

@[expose] public section
/-! Reflection symmetry converts uniform second derivative bounds into
first derivative bounds with a factor of the distance from the axis. -/
noncomputable section
namespace Gases.Pole
open Real Set Filter Topology
open scoped ContDiff

variable {C L : ℝ → ℝ} {e x y t : ℝ} {F : Space → ℝ}
lemma f_reflect (u v t : ℝ) : f u (-v) t = f v (-u) t := by
  have hb : b u (-v) = b v (-u) := by unfold b; ring
  unfold f; rw [hb]; ring

lemma corr_equal (hc : CosExp C) (he : e ≠ 0) {u v : ℝ} (hr : r2 x y = r2 u v)
    (hf : f (cos (e*x)) (-cos (e*y)) t = f (cos (e*u)) (-cos (e*v)) t) :
    correction C L t (e,x,y) = correction C L t (e,u,v) := by
  rw [denominator_expansion hc,denominator_expansion hc,hr] at hf
  have eq := mul_left_cancel₀ (pow_ne_zero 6 he) (add_left_cancel hf)
  unfold correction cutoff remPhi remU
  simp only [hr,eq]

def rotate (F : Space → ℝ) (z : Space) := F (z.1,z.2.1+z.2.2,z.2.1-z.2.2)

lemma corr_symmetric (hc : CosExp C) (he : e ≠ 0) (L : ℝ → ℝ) (t x y : ℝ) :
    correction C L t (e,-x,y) = correction C L t (e,x,y) ∧
    rotate (correction C L t) (e,-x,y) = rotate (correction C L t) (e,x,y) := by
  constructor
  · exact corr_equal hc he (by simp [r2]) (by simp [mul_neg,cos_neg])
  · unfold rotate
    apply corr_equal hc he
    · unfold r2; ring
    simp only
    rw [show e*(-x+y) = -(e*(x-y)) by ring, show e*(-x-y) = -(e*(x+y)) by ring,
      cos_neg,cos_neg,f_reflect]

lemma rotating_small (hC : AnalyticAt ℝ C 0) (hL : AnalyticAt ℝ L 0) (t : ℝ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ p ∈ box, small (rotate (correction C L t)) (e,p) := by
  apply uniform_small
  intro u v
  have hg : ContDiffAt ℝ ∞ (fun z : Space => (z.1,z.2.1+z.2.2,z.2.1-z.2.2)) (0,u,v) := by
    fun_prop
  exact (correction_smooth hC hL t (u+v) (u-v)).comp (0,u,v) hg

lemma axis_estimate (h : ∀ p ∈ box, small F (e,p)) (hs : ∀ z, F (e,-z,y) = F (e,z,y))
    (hxy : (x,y) ∈ box) (hx : x ≠ 0) :
    ∃ d : ℝ, e^2*dx F (e,x,y) = d*x ∧ |d| < 1/12 := by
  let f := fun z => F (e,z,y)
  have reg : ∀ z ∈ Icc (-2:ℝ) 2, ContDiffAt ℝ 2 f z :=
    fun z hz => (h (z,y) ⟨hz,hxy.2⟩).1.comp z
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have der : ∀ z ∈ Icc (-2:ℝ) 2, HasDerivAt (deriv f) (deriv (deriv f) z) z :=
    fun z hz => (((reg z hz).derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv f) z).differentiableAt
      one_ne_zero).hasDerivAt
  have h₀ : (0:ℝ) ∈ Icc (-2:ℝ) 2 := by norm_num
  have z0 : deriv f 0 = 0 := at_reflection ((reg 0 h₀).differentiableAt (by norm_num))
    (fun z => by simpa [f] using! hs z)
  have ex : ∃ c ∈ Icc (-2:ℝ) 2, deriv f x = deriv (deriv f) c * x := by
    rcases lt_or_gt_of_ne hx with neg | pos
    · have sub := Icc_subset_Icc hxy.1.1 h₀.2
      obtain ⟨c,hc,hc'⟩ := BG.slope neg (fun z hz => der z (sub hz))
      rw [z0] at hc'
      exact ⟨c,sub (Ioo_subset_Icc_self hc),by linarith [(eq_div_iff (sub_pos.mpr neg).ne').mp hc']⟩
    · have sub := Icc_subset_Icc h₀.1 hxy.1.2
      obtain ⟨c,hc,hc'⟩ := BG.slope pos (fun z hz => der z (sub hz))
      rw [z0] at hc'
      exact ⟨c,sub (Ioo_subset_Icc_self hc),by linarith [(eq_div_iff (sub_pos.mpr pos).ne').mp hc']⟩
  obtain ⟨c,hc,eq⟩ := ex
  refine ⟨e^2 * deriv (deriv f) c,?_,(h (c,y) ⟨hc,hxy.2⟩).2.1⟩
  change e^2 * deriv f x = _
  rw [eq,mul_assoc]

def chart (F : Space → ℝ) (k e x y : ℝ) :=
  -1/2*log (e^2*(k*r2 x y)/2) + e^2*(k*r2 x y)/12 + e^4*F (e,x,y)

lemma dchart {k : ℝ} (hk : 1 ≤ k) (he : 0 < e) (hr : 0 < r2 x y)
    (hf : ContDiffAt ℝ 2 F (e,x,y)) :
    HasDerivAt (fun z => chart F k e z y)
      (-x/r2 x y + e^2*k*x/6 + e^4*dx F (e,x,y)) x := by
  have hg : ContDiffAt ℝ 2 (fun z => F (e,z,y)) x :=
    hf.comp x (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have hp := zero_lt_one.trans_le hk
  have H := ((dr2 x y).const_mul k).const_mul (e^2)
  convert! ((((H.div_const 2).log (by positivity)).const_mul (-1/2)).add
    (H.div_const 12)).add (((hg.differentiableAt (by norm_num)).hasDerivAt).const_mul (e^4)) using 1
  unfold dx
  field_simp
  ring

theorem chart_force {k : ℝ} (hk : 1 ≤ k) (he : e ∈ Ioo (0:ℝ) (1/2))
    (hx : x ≠ 0) (hr : k*r2 x y ≤ 4) (h : ∀ p ∈ box, small F (e,p))
    (hs : ∀ z, F (e,-z,y) = F (e,z,y)) :
    x * deriv (fun z => chart F k e z y) x < 0 := by
  have r : 0 < r2 x y := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have b := in_box (show r2 x y ≤ 4 by nlinarith)
  obtain ⟨d,hd,hd'⟩ := axis_estimate h hs b hx
  rw [(dchart hk he.1 r (h _ b).1).deriv]
  have ee : e^2 < 1/4 := by nlinarith [he.1,he.2]
  have dk : d < k/12 := by linarith [(abs_lt.mp hd').2]
  have u : e^2*k/6 + e^2*d < k/4 := by
    linarith [mul_lt_mul_of_pos_left dk (sq_pos_of_pos he.1),
      mul_lt_mul_of_pos_right ee (zero_lt_one.trans_le hk)]
  have lt : -1/r2 x y + e^2*k/6 + e^2*d < 0 := by
    have hu : k/4 ≤ 1/r2 x y := (le_div_iff₀ r).mpr (by linarith)
    rw [neg_div]
    linarith
  calc
    _ = x^2 * (-1/r2 x y + e^2*k/6 + e^2*d) := by
      linear_combination x*e^2 * hd
    _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx) lt

lemma chart_original (C L : ℝ → ℝ) (t e x y : ℝ) :
    chart (correction C L t) 1 e x y = annulus C L t e x y := by
  simp [chart,annulus]

lemma chart_rotated (C L : ℝ → ℝ) (t e x y : ℝ) :
    chart (rotate (correction C L t)) 2 e x y = annulus C L t e (x+y) (x-y) := by
  unfold chart annulus rotate
  rw [show r2 (x+y) (x-y) = 2*r2 x y by unfold r2; ring]

theorem annulus_forces (hC : AnalyticAt ℝ C 0) (hc : CosExp C) (hL : AnalyticAt ℝ L 0) (t : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x y, x ≠ 0 →
      (r2 x y ≤ 4 → x * deriv (fun z => annulus C L t e z y) x < 0) ∧
      (2*r2 x y ≤ 4 → x * deriv (fun z => annulus C L t e (z+y) (z-y)) x < 0) := by
  filter_upwards [(uniform_correction hC hL t).filter_mono nhdsWithin_le_nhds,
    (rotating_small hC hL t).filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT
    (by norm_num : (0:ℝ) < 1/2)] with e h₁ h₂ he
  intro x y hx
  constructor
  · intro h
    simp_rw [← chart_original]
    exact chart_force le_rfl he hx (by rwa [one_mul]) h₁
      (fun z => (corr_symmetric hc he.1.ne' L t z y).1)
  · intro h
    simp_rw [← chart_rotated]
    exact chart_force (by norm_num) he hx h h₂
      (fun z => (corr_symmetric hc he.1.ne' L t z y).2)

end Gases.Pole
