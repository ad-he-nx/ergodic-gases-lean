module

public import Gases.Models

public import Gases.AnalyticForces

@[expose] public section
/-! The quotient in Section 5 with its removable singularities filled in.
Here all functions are defined on the universal cover. -/
noncomputable section
namespace Gases.Approx
open Real Set Filter Topology Pole Surface
open scoped ContDiff
set_option maxHeartbeats 600000
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {P F G : Scalar} {δ e t x y : ℝ}

def D (t x y : ℝ) := f (cos x) (cos y) t
def star (t x y : ℝ) := 1/(D t x y + H x y)
def extend (P : Scalar) (t e x y : ℝ) :=
  if H x y = 0 then 1/(D t x y*(D t x y + H x y))
  else (A P t e x y - star t x y)/H x y

def rebuild (t : ℝ) (G : Scalar) (x y : ℝ) := star t x y + change G x y

lemma Analytic₂.smooth (h : Analytic₂ F) : Smooth₂ F :=
  contDiff_iff_contDiffAt.mpr (fun z => (h z).contDiffAt)

lemma D_symm (t : ℝ) : Symmetric (D t) := by
  constructor <;> intro x y
  · rw [D,D,cos_neg]
  · exact f_comm _ _ _
  · unfold D f b; rw [cos_add_pi,cos_add_pi]; ring

lemma star_symm (t : ℝ) : Symmetric (star t) := by
  have h := (D_symm t).add H_symm
  exact ⟨fun x y => congrArg (fun z => 1/z) (h.even x y),
    fun x y => congrArg (fun z => 1/z) (h.swap x y),
    fun x y => congrArg (fun z => 1/z) (h.shift x y)⟩

lemma extend_symm (d : Data P t e) : Symmetric (extend P t e) := by
  constructor <;> intro x y <;> unfold extend
  · rw [H_symm.even,(D_symm t).even,reflect d,(star_symm t).even]
  · rw [H_symm.swap x y,(D_symm t).swap x y,swap d x y,(star_symm t).swap x y]
  · rw [H_symm.shift,(D_symm t).shift,translate d,(star_symm t).shift]

lemma star_safe (ht : Param t) (x y : ℝ) : 0 < D t x y + H x y :=
  reference_safe ht (cos_mem x) (cos_mem y)

lemma D_analytic (t : ℝ) : Analytic₂ (D t) := by
  intro p
  unfold D f b
  fun_prop

lemma H_analytic : Analytic₂ H := by
  intro p
  unfold H weight
  fun_prop

lemma star_analytic (ht : Param t) : Analytic₂ (star t) := by
  intro p
  exact analyticAt_const.div (((D_analytic t) p).add (H_analytic p)) (star_safe ht p.1 p.2).ne'

lemma rebuild_analytic (ht : Param t) (g : Analytic₂ G) : Analytic₂ (rebuild t G) :=
  fun p => (star_analytic ht p).add ((H_analytic p).mul (g p))

lemma H_zero (h : H x y = 0) : cos x = cos y :=
  sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)

lemma H_outside (e : ℝ) (h : H x y = 0) : ¬ (cos x*cos y < 0 ∧ radius e x y ≤ 4) := by
  intro hc
  have hn := hc.1
  rw [H_zero h] at hn
  exact (mul_self_nonneg _).not_gt hn

theorem rebuild_extend (d : Data P t e) : rebuild t (extend P t e) = A P t e := by
  funext x y
  unfold rebuild change
  by_cases h : H x y = 0
  · rw [h,zero_mul,add_zero,A_exterior d (H_outside e h),star,h,add_zero]
    rfl
  rw [extend,if_neg h,mul_div_cancel₀ _ h]
  ring

lemma D_at_zero (ht : Param t) (h : H x y = 0) : 0 < D t x y := by
  have h' := star_safe ht x y
  rwa [h,add_zero] at h'

lemma extend_at_zero (d : Data P t e) (h : H x y = 0) :
    (fun p : Point => extend P t e p.1 p.2) =ᶠ[𝓝 (x,y)]
      (fun p => 1/(D t p.1 p.2*(D t p.1 p.2 + H p.1 p.2))) := by
  filter_upwards [outside_A_near d (H_outside e h),
    ((D_analytic t) (x,y)).continuousAt.eventually (lt_mem_nhds (D_at_zero d.param h))]
    with p hp hD
  change A P t e p.1 p.2 = 1/f (cos p.1) (cos p.2) t at hp
  rw [extend]
  split
  · rfl
  next h' =>
    rw [hp,extension_identity (show 0 < f (cos p.1) (cos p.2) t from hD)]
    change (star t p.1 p.2 + H p.1 p.2 * _ - star t p.1 p.2) / H p.1 p.2 = _
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ h']
    rfl

lemma extend_at_nonzero (P : Scalar) (t e : ℝ) (h : H x y ≠ 0) :
    (fun p : Point => extend P t e p.1 p.2) =ᶠ[𝓝 (x,y)]
      (fun p => (A P t e p.1 p.2 - star t p.1 p.2)/H p.1 p.2) := by
  filter_upwards [(H_analytic (x,y)).continuousAt.eventually_ne h] with p hp
  exact if_neg hp

theorem extend_smooth (d : Data P t e) : Smooth₂ (extend P t e) := by
  rw [Smooth₂,contDiff_iff_contDiffAt]
  rintro ⟨x,y⟩
  have hD := (D_analytic t) (x,y)
  have hh := H_analytic (x,y)
  by_cases h : H x y = 0
  · have den := mul_pos (D_at_zero d.param h) (star_safe d.param x y)
    refine ContDiffAt.congr_of_eventuallyEq ?_ (extend_at_zero d h)
    exact (analyticAt_const.div (hD.mul (hD.add hh)) den.ne').contDiffAt
  refine ContDiffAt.congr_of_eventuallyEq ?_ (extend_at_nonzero P t e h)
  exact ((A_smooth d).contDiffAt.sub (star_analytic d.param (x,y)).contDiffAt).div
    hh.contDiffAt h

theorem rebuild_eq (d : Data P t e) (G : Scalar) :
    rebuild t G = perturb P t e (fun x y => G x y - extend P t e x y) := by
  funext x y
  unfold perturb
  rw [← rebuild_extend d]
  unfold rebuild change
  ring

lemma wall_analytic : ∀ x, AnalyticAt ℝ W x := by
  intro x
  have h : AnalyticAt ℝ (fun z => 2 * Gases.d (cos z)) x := by unfold Gases.d; fun_prop
  exact analyticAt_const.div h (mul_ne_zero (by norm_num) (d_pos _).ne')

lemma wallModel_analytic (h : Analytic₂ F) : Analytic₂ (wallModel F) := by
  intro p
  exact ((h p).neg.sub ((wall_analytic p.1).comp analyticAt_fst)).sub
    ((wall_analytic p.2).comp analyticAt_snd)

lemma squareModel_analytic (h : Analytic₂ F) : Analytic₂ (squareModel F) := by
  intro p
  have H : AnalyticAt ℝ (fun p : Point => (p.1+p.2,p.1-p.2)) p := by fun_prop
  exact ((h _).comp H).neg

/-- All closeness assumptions concern the *quotient*. No bound on a force
or sign is a hypothesis. The existence of interpolating analytic approximants
is separate from this stability result. -/
theorem analytic_stability (ht : Param t) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ P, Data P t e ∧ MetricProperties P t e ∧
      Smooth₂ (extend P t e) ∧ Symmetric (extend P t e) ∧
      rebuild t (extend P t e) = A P t e ∧
      ∃ δ > 0, ∀ G, Analytic₂ G → Small (fun x y => G x y - extend P t e x y) δ →
        Analytic₂ (rebuild t G) ∧ Analytic₂ (wallModel (rebuild t G)) ∧
        Analytic₂ (squareModel (rebuild t G)) ∧ Forces (rebuild t G) := by
  filter_upwards [data_margin ht] with e h
  obtain ⟨P,d,m,hm,md⟩ := h
  obtain ⟨δ,hd,hδ⟩ := stability d hm md
  refine ⟨P,d,metric_properties d,extend_smooth d,extend_symm d,rebuild_extend d,δ,hd,?_⟩
  intro G g s
  have H := rebuild_analytic ht g
  exact ⟨H,wallModel_analytic H,squareModel_analytic H,
    (rebuild_eq d G).symm ▸ hδ _ s⟩

end Gases.Approx
