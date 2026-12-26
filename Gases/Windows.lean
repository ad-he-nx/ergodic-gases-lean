module

public import Gases.CommonCover
public import Gases.Recurrence

@[expose] public section
/-! Compact negative curvature windows for the two possible directions
of the geodesic flow. -/
noncomputable section
namespace Gases.Returns
open MeasureTheory Set Real Topology Filter Surface

variable {X : Type*} [TopologicalSpace X] {Φ : ℝ → X → X} {K : X → ℝ} {σ : ℝ}

def window (Φ : ℝ → X → X) (K : X → ℝ) (σ h : ℝ) :=
  {x | ∀ s ∈ Icc 0 h, K (Φ (σ*s) x) ≤ -h}

def width (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
lemma width_pos (i : ℕ) : 0 < width i := by unfold width; positivity
lemma width_le (i : ℕ) : width i ≤ 1 := by
  rw [width,div_le_iff₀ (by positivity),one_mul]
  simp

lemma window_closed (act : TorusAction Φ) (hk : Continuous K) (σ h : ℝ) :
    IsClosed (window Φ K σ h) := by
  simp only [window,setOf_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_le (hk.comp (Dynamics.TorusAction.atTime act _)) continuous_const

lemma in_window (act : TorusAction Φ) (hk : Continuous K) {x : X} (hx : K x < 0) (σ : ℝ) :
    ∃ i : ℕ, x ∈ window Φ K σ (width i) := by
  have H : Continuous (fun s : ℝ => K (Φ (σ*s) x)) :=
    hk.comp (act.joint.comp ((continuous_const.mul continuous_id).prodMk continuous_const))
  have ho : IsOpen {s : ℝ | K (Φ (σ*s) x) < K x / 2} := isOpen_lt H continuous_const
  have hz : (0 : ℝ) ∈ {s : ℝ | K (Φ (σ*s) x) < K x / 2} := by
    simp only [mem_setOf_eq,mul_zero,act.start]
    linarith
  obtain ⟨δ,hd,hδ⟩ := Metric.isOpen_iff.mp ho _ hz
  have L : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi,hi'⟩ := ((L.eventually (gt_mem_nhds hd)).and
    (L.eventually (gt_mem_nhds (show 0 < -(K x / 2) by linarith)))).exists
  refine ⟨i,fun s hs => ?_⟩
  have h : K (Φ (σ*s) x) < K x / 2 := hδ (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans_lt hi)
  linarith

lemma step_iterate (act : TorusAction Φ) (σ : ℝ) (x : X) (n : ℕ) :
    (Φ σ)^[n] x = Φ (σ*n) x := by
  induction n with
  | zero => simp [act.start]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,act.action,Nat.cast_succ,mul_add,mul_one,add_comm]

lemma slide (act : TorusAction Φ) {x : X} {j : ℕ} {h : ℝ}
    (hit : (Φ σ)^[j] x ∈ window Φ K σ h)
    (s : ℝ) (hs : s ∈ Icc (j : ℝ) (j+h)) : K (Φ (σ*s) x) ≤ -h := by
  rw [step_iterate act] at hit
  have h' := hit (s-j) ⟨sub_nonneg.mpr hs.1,by linarith [hs.2]⟩
  rwa [act.action,show σ*(s-j) + σ*j = σ*s by ring] at h'

end Gases.Returns

namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
open Cap (Path)
variable {N : ℕ} {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ : ℝ}

def gaussianOn (F : ℝ → ℝ → ℝ) (N : ℕ) (x : Bundle N) :=
  asMap (gaussian F) (representative N x).1

lemma gaussian_proj (d : Data P t e) (N : ℕ) (p : State) :
    gaussianOn (metricLog P t e) N (proj N p) = asMap (gaussian (metricLog P t e)) p.1 :=
  (curvature_deck d).compatible (proj_rep _)

lemma gaussianOn_cont (d : Data P t e) (N : ℕ) :
    Continuous (gaussianOn (metricLog P t e) N) := by
  rw [(proj_quot N).continuous_iff]
  simp only [Function.comp_def,gaussian_proj d]
  exact (gaussian_continuous (log_smooth d)).comp continuous_fst

def directed (σ : ℝ) (q : Path) : Path where
  x t := q.x (σ*t)
  y t := q.y (σ*t)
  u t := σ * q.u (σ*t)
  v t := σ * q.v (σ*t)

lemma directed_geodesic {q : Path} (dir : σ^2 = 1) (g : ∀ s, Geodesic F q s) (s : ℝ) :
    Geodesic F (directed σ q) s := by
  have h := g (σ*s)
  have ds : HasDerivAt (fun z => σ*z) σ s := by
    simpa using! (hasDerivAt_id' s).const_mul σ
  have w : (directed σ q).w s = q.w (σ*s) := by
    simp only [Cap.Path.w,directed,mul_pow,dir,one_mul]
  have l : along F (directed σ q) s = σ * along F q (σ*s) := by
    unfold along
    simp only [directed]
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert! h.dx.comp s ds using 1
    exact mul_comm _ _
  · convert! h.dy.comp s ds using 1
    exact mul_comm _ _
  · rw [w,l]
    convert! (h.du.comp s ds).const_mul σ using 1
    simp only [directed]
    linear_combination -(q.w (σ*s) * gradX F (q.x (σ*s)) (q.y (σ*s))) * dir
  · rw [w,l]
    convert! (h.dv.comp s ds).const_mul σ using 1
    simp only [directed]
    linear_combination -(q.w (σ*s) * gradY F (q.x (σ*s)) (q.y (σ*s))) * dir
  · rw [w]
    exact h.speed

end Gases.Surface
