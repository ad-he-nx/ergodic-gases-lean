module

public import Gases.Global
public import Gases.Hessian

@[expose] public section
/-! Compact fundamental boxes and the geodesic vector field in angle
coordinates. Multiplying the field by a smooth function of the log scale
also covers the clocks for the mechanical flows. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE
open scoped NNReal ContDiff
abbrev State := Point × ℝ
def px : Point := (2*π,0)
def py : Point := (0,2*π)

structure Deck {E : Type*} (f : State → E) : Prop where
  x : Function.Periodic f (px,0)
  y : Function.Periodic f (py,0)
  dir : Function.Periodic f (0,2*π)

lemma shift_df {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → H} {c : E}
    (h : Function.Periodic f c) : Function.Periodic (fderiv ℝ f) c := by
  intro x
  rw [← fderiv_comp_add_right,show (fun z => f (z+c)) = f from funext h]

lemma Deck.diff {f : State → State} (h : Deck f) : Deck (fderiv ℝ f) :=
  ⟨shift_df h.x,shift_df h.y,shift_df h.dir⟩

lemma Deck.representative {E : Type*} {f : State → E} (h : Deck f) (p : State) :
    ∃ z ∈ (Icc 0 (2*π) ×ˢ Icc 0 (2*π)) ×ˢ Icc 0 (2*π), f z = f p := by
  have rep (r : ℝ) : ∃ n : ℤ, r - n • (2*π) ∈ Icc 0 (2*π) := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) r 0
    rw [zero_add] at hn
    exact ⟨n,Ico_subset_Icc_self hn⟩
  obtain ⟨n,hn⟩ := rep p.1.1
  obtain ⟨m,hm⟩ := rep p.1.2
  obtain ⟨k,hk⟩ := rep p.2
  refine ⟨p - n • (px,(0:ℝ)) - m • (py,(0:ℝ)) - k • ((0:Point),2*π),?_,?_⟩
  · simpa only [mem_prod,px,py,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_zero,Prod.snd_zero,smul_zero,sub_zero] using And.intro (And.intro hn hm) hk
  · rw [h.dir.sub_zsmul_eq,h.y.sub_zsmul_eq,h.x.sub_zsmul_eq]

lemma Deck.bounded {E : Type*} [NormedAddCommGroup E] {f : State → E} (h : Deck f)
    (hc : Continuous f) : ∃ C : ℝ≥0, ∀ z, ‖f z‖ ≤ C := by
  have hI : IsCompact (Icc 0 (2*π)) := isCompact_Icc
  obtain ⟨C,hC⟩ := ((hI.prod hI).prod hI).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C.toNNReal,fun p => ?_⟩
  obtain ⟨z,hz,he⟩ := h.representative p
  rw [← he]
  exact (hC z hz).trans (Real.le_coe_toNNReal _)

lemma Deck.controlled {f : State → State} (h : Deck f) (hc : ContDiff ℝ ∞ f) :
    Controlled f := by
  obtain ⟨K,hK⟩ := h.diff.bounded (hc.continuous_fderiv (by simp))
  exact ⟨h.bounded hc.continuous,K,lipschitzWith_of_nnnorm_fderiv_le
    (hc.differentiable (by simp)) (fun p => hK p)⟩

def turn (F : ℝ → ℝ → ℝ) (p : State) :=
  asMap (gradY F) p.1 * cos p.2 - asMap (gradX F) p.1 * sin p.2

def vector (F : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (p : State) : State :=
  let v := w (asMap F p.1)
  ((v * cos p.2, v * sin p.2), v * turn F p)

variable {F P : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {t e : ℝ}

lemma vector_smooth (h : Smooth₂ F) (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (vector F w) := by
  have q : ContDiff ℝ ∞ (fun z : State => w (asMap F z.1)) :=
    hw.comp ((show ContDiff ℝ ∞ (asMap F) from h).comp contDiff_fst)
  have a : ContDiff ℝ ∞ (fun z : State => asMap (gradX F) z.1) :=
    (show ContDiff ℝ ∞ (asMap (gradX F)) from smooth_X h).comp contDiff_fst
  have b : ContDiff ℝ ∞ (fun z : State => asMap (gradY F) z.1) :=
    (show ContDiff ℝ ∞ (asMap (gradY F)) from smooth_Y h).comp contDiff_fst
  have c := (contDiff_snd (𝕜 := ℝ) (n := ∞) (E := Point) (F := ℝ)).cos
  have s := (contDiff_snd (𝕜 := ℝ) (n := ∞) (E := Point) (F := ℝ)).sin
  exact ((q.mul c).prodMk (q.mul s)).prodMk (q.mul ((b.mul c).sub (a.mul s)))

lemma vector_period (h : Smooth₂ F) (w : ℝ → ℝ) {v : Point}
    (hv : Function.Periodic (asMap F) v) : Function.Periodic (vector F w) (v,0) := by
  intro z
  simp only [vector,turn,Prod.fst_add,Prod.snd_add,add_zero,hv _,differential_X h,
    differential_Y h,shift_df hv _]

lemma log_x (P : ℝ → ℝ → ℝ) (t e : ℝ) :
    Function.Periodic (asMap (metricLog P t e)) px := by
  intro z
  simp [asMap,px,metricLog,radius,localCoord,extPhi] <;> congr 1 <;> exact Subsingleton.elim _ _

lemma log_y (P : ℝ → ℝ → ℝ) (t e : ℝ) :
    Function.Periodic (asMap (metricLog P t e)) py := by
  intro z
  simp [asMap,py,metricLog,radius,localCoord,extPhi] <;> congr 1 <;> exact Subsingleton.elim _ _

lemma deck_vector (d : Data P t e) (w : ℝ → ℝ) : Deck (vector (metricLog P t e) w) := by
  refine ⟨vector_period (log_smooth d) _ (log_x P t e),
    vector_period (log_smooth d) _ (log_y P t e),fun z => ?_⟩
  simp [vector,turn]

theorem lifted_flow (d : Data P t e) (hw : ContDiff ℝ ∞ w) :
    ∃ Φ, CompleteFlow (vector (metricLog P t e) w) Φ :=
  ((deck_vector d w).controlled (vector_smooth (log_smooth d) hw)).global

end Gases.Surface
