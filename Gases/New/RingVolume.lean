module

public import Gases.New.RingBoxes

@[expose] public section
/-! Lower bound for every torus image of a phase ball centered on the
energy-momentum shell. We use simultaneous perturbations of the positions
and of the velocity direction in the zero-momentum hyperplane. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Metric Filter
open scoped ENNReal

variable {n : ℕ} {a κ δ : ℝ}

lemma disk_mass [Nontrivial (Hyper n)] {v : Hyper n} (hv : ‖v‖ = 1/2)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ENNReal.ofReal ((δ/16)^n) ≤ diskLaw n (ball v δ) := by
  have he : ball v δ ⊆ ball (0:Hyper n) 1 := by
    intro w hw
    rw [mem_ball,dist_eq_norm] at hw
    rw [mem_ball,dist_zero_right]
    linarith [norm_sub_norm_le w v]
  have hf : Module.finrank ℝ (Hyper n) ≤ n := by
    simpa using! (Hyper n).finrank_le
  rw [diskLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' isOpen_ball.measurableSet,
    inter_eq_left.mpr he,Measure.addHaar_ball volume v hd.le,mul_left_comm,
    ENNReal.inv_mul_cancel (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne,mul_one]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) (show δ/16 ≤ δ by linarith) n).trans
    (pow_le_pow_of_le_one hd.le (by linarith) hf))

lemma direction_bounds {v w : Hyper n} (hv : ‖v‖ = 1/2)
    (hd' : δ ≤ 1/2) (hw : w ∈ ball v δ) (i : Fin n) :
    |w.val i / ‖w‖| ≤ 1 ∧ |w.val i / ‖w‖ - v.val i / ‖v‖| ≤ 4*δ := by
  rw [mem_ball,dist_eq_norm] at hw
  have hn := (abs_norm_sub_norm_le w v).trans_lt hw
  have hp : 0 < ‖w‖ := by linarith [(abs_lt.mp hn).1]
  have he : |w.val i / ‖w‖| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    simpa using! PiLp.norm_apply_le w.val i
  have hw' : |w.val i - v.val i| < δ := by
    have hc := PiLp.norm_apply_le (w-v).val i
    rw [Real.norm_eq_abs] at hc
    exact hc.trans_lt hw
  refine ⟨he,?_⟩
  rw [hv,show w.val i / ‖w‖ - v.val i / (1/2) =
      -(w.val i / ‖w‖) * 2 * (‖w‖-‖v‖) + 2 * (w.val i - v.val i) by
        rw [hv]; field_simp; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [mul_le_mul_of_nonneg_right he (abs_nonneg (‖w‖-‖v‖))]

variable [NeZero n]

lemma available_lip (hk : Small κ) (x y : Vec n) :
    |available κ x - available κ y| ≤ ‖x-y‖ := by
  have h (k θ : ℝ) : |mode x k θ ^ 2 - mode y k θ ^ 2| ≤ 2*(|k| *‖x-y‖) := by
    rw [sq_sub_sq,abs_mul]
    have hu (z : Vec n) : |mode z k θ| ≤ 1 := mean_bound fun i => abs_cos_le_one _
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith [hu x,hu y]))
      (mode_lip _ _ _ _) (abs_nonneg _) (by norm_num)
  have h' (k : ℝ) : |power x k - power y k| ≤ 4*(|k| *‖x-y‖) := by
    unfold power
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith [h k 0,h k (-(π/2))])
  have hc : |contrast x - contrast y| ≤ 12*‖x-y‖ := by
    unfold contrast
    rw [sub_sub_sub_comm]
    have h₁ := h' 1
    have h₂ := h' 2
    norm_num at h₁ h₂
    exact (abs_sub _ _).trans (by linarith)
  rw [available,available,sub_sub_sub_cancel_left,←mul_sub,abs_mul,abs_sub_comm,abs_of_pos hk.1]
  have he := mul_le_mul hk.2 hc (abs_nonneg _) (by norm_num)
  linarith [norm_nonneg (x-y)]

lemma available_wrap (κ : ℝ) (x : Vec n) : available κ (lift (wrap x)) = available κ x := by
  have hh : potential 1 (lift (wrap x)) = potential 1 x :=
    potential_translate (a := 0) (by intro i; simp)
  rw [potential_modes,potential_modes] at hh
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hc : contrast (lift (wrap x)) = contrast x := mul_left_cancel₀ h (by linarith)
  rw [available,available,hc]


def speed (κ : ℝ) (x : Vec n) : ℝ := √((n:ℝ)*available κ x)

lemma speed_sq (hk : Small κ) (x : Vec n) : speed κ x ^ 2 = (n:ℝ)*available κ x :=
  Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (available_pos hk _).le)

lemma speed_bounds (hn : 3 ≤ n) (hk : Small κ) (x : Vec n) :
    1 ≤ speed κ x ∧ speed κ x ≤ 2*n := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hl,hu⟩ := available_bound hk x
  constructor
  · exact le_of_sq_le_sq (by rw [speed_sq hk]; nlinarith [hk.2]) (sqrt_nonneg _)
  · exact le_of_sq_le_sq (by rw [speed_sq hk]; nlinarith [hk.2]) (by positivity)

lemma speed_lip (hn : 3 ≤ n) (hk : Small κ) (x y : Vec n) :
    |speed κ x - speed κ y| ≤ n * ‖x-y‖ := by
  have h : 1 ≤ |speed κ x + speed κ y| :=
    le_trans (by linarith [(speed_bounds hn hk x).1,(speed_bounds hn hk y).1]) (le_abs_self _)
  calc
    _ ≤ |speed κ x + speed κ y| * |speed κ x - speed κ y| :=
      le_mul_of_one_le_left (abs_nonneg _) h
    _ = n*|available κ x - available κ y| := by
      rw [←abs_mul,←sq_sub_sq,speed_sq hk,speed_sq hk,←mul_sub,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (available_lip hk x y) (Nat.cast_nonneg _)

lemma center_vector (hk : Small κ) {p : State n} (hp : p ∈ shell κ n) :
    ∃ v : Hyper n, ‖v‖ = 1/2 ∧ ∀ i, speed κ p.1 * (v.val i / ‖v‖) = p.2 i := by
  let w : Hyper n := ⟨WithLp.toLp 2 p.2,hp.1⟩
  have hw : ‖w‖ ^ 2 = (n:ℝ) * available κ p.1 := by
    rw [hyper_sq]
    exact ((shell_iff _ p.1 p.2).mp hp).2
  have hpos : 0 < (n:ℝ) * available κ p.1 :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (available_pos hk _)
  have hw' : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  let r := (2*‖w‖)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hrw : ‖r • w‖ = 1/2 := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    unfold r
    field_simp
  refine ⟨r • w,hrw,fun i => ?_⟩
  rw [speed,← hw,sqrt_sq hw'.le,hrw,Submodule.coe_smul,PiLp.smul_apply,smul_eq_mul]
  change ‖w‖ * (r*p.2 i/(1/2)) = p.2 i
  unfold r
  field_simp


lemma vector_box (hn : 3 ≤ n) (hk : Small κ) {p : State n} {v : Hyper n}
    (hv : ‖v‖ = 1/2) (he : ∀ i, speed κ p.1 * (v.val i / ‖v‖) = p.2 i)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (ha : 9*n*δ < a) :
    arcs p.1 δ ×ˢ ball v δ ⊆ sample κ ⁻¹' (cover '' ball p a) := by
  rintro ⟨x,w⟩ ⟨hx,hw⟩
  obtain ⟨y,rfl,hy⟩ := arcs_lifts (x := p.1) hx
  let z := (sample κ (wrap y,w)).2
  refine ⟨(y,z),?_,rfl⟩
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hy' : ‖y-p.1‖ ≤ δ :=
    (pi_norm_le_iff_of_nonneg hd.le).mpr fun i => by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using! (hy i).le
  have hxy := (speed_lip hn hk y p.1).trans
    (mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg _))
  have hs : |speed κ p.1| ≤ 2*n := by
    rw [abs_of_nonneg (show 0 ≤ speed κ p.1 by unfold speed; positivity)]
    exact (speed_bounds hn hk p.1).2
  rw [mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff]
  refine ⟨hy'.trans_lt (by nlinarith),lt_of_le_of_lt ?_ ha⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  obtain ⟨hw1,hw2⟩ := direction_bounds hv hd' hw i
  change ‖√((n:ℝ)*available κ (lift (wrap y))) * (w.val i / ‖w‖) - p.2 i‖ ≤ _
  rw [Real.norm_eq_abs,available_wrap,←speed,←he i,
    show speed κ y * (w.val i / ‖w‖) - speed κ p.1 * (v.val i / ‖v‖) =
      (speed κ y - speed κ p.1) * (w.val i / ‖w‖) +
       speed κ p.1 * (w.val i / ‖w‖ - v.val i / ‖v‖) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul hxy hw1 (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hs hw2 (abs_nonneg _) (by positivity)
  linarith

theorem shell_lower (hn : 3 ≤ n) (hk : Small κ) {p : State n} (hp : p ∈ shell κ n)
    (ha : 0 < a) (ha' : a ≤ 1) :
    ENNReal.ofReal ((a/(256*n))^(2*n)) ≤ shellLaw κ n (cover '' ball p a) := by
  haveI := hyper_nontrivial hk (show 2 ≤ n by omega)
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  let δ := a / (16*n)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ha'' : 9*n*δ < a := by
    unfold δ
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨v,hv,he⟩ := center_vector hk hp
  haveI := positions_probability hk n
  rw [shellLaw,Measure.map_apply (sample_meas κ) (cover_open _ isOpen_ball).measurableSet]
  apply le_trans _ (measure_mono (vector_box hn hk hv he hd hd' ha''))
  rw [Measure.prod_prod]
  have hl := (arcs_bounds hn hk p.1 hd (by linarith)).1
  have h := mul_le_mul' hl (disk_mass hv hd hd')
  rw [← ENNReal.ofReal_mul (by positivity),←pow_add,←two_mul,
    show δ/16 = a/(256*n) by unfold δ; field_simp; ring] at h
  exact h

end Gases.RingGas
