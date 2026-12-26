module

public import Gases.AnalyticBlend

@[expose] public section
/-! The jet interpolation problem reduces to ordinary approximation of a
smooth symmetric function. This reduction is constructive for the particular
Euclidean circles and exponential cap profile used here. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface
open scoped Classical ContDiff
set_option maxHeartbeats 600000
variable {e t a : ℝ} {p : Point} {j : Index} {P Q : Scalar}

def interpolate (P : Scalar) (t e : ℝ) (Q : Scalar) (x y : ℝ) :=
  extend P t e x y + window e x y * (Q x y - rest P t e x y)

def top (t e : ℝ) (j : Index) (Q : Scalar) (p : Point) :=
  L e j p * Q p.1 p.2 + H p.1 p.2 * (loc e j p - star t p.1 p.2 +
    L e j p * (capSum (off j) e p - star t p.1 p.2 * sum (off j) (size e) p))

lemma top_analytic (d : Data P t e) (h : regularAt e j p) (hq : Analytic₂ Q) :
    AnalyticAt ℝ (top t e j Q) p := by
  have hs := star_analytic d.param p
  have hl := L_analytic e j p
  exact (hl.mul (hq p)).add ((H_analytic p).mul (((loc_analytic (size_pos d) j p).sub hs).add
    (hl.mul ((capSum_analytic (size_pos d) h).sub (hs.mul (sum_analytic h))))))

private lemma blend_identity {F H S C R T Q L : ℝ} (h : L ≠ 0) :
    F * (L * (1 + H^2 * T) + H^2) +
      L * (Q - (F + H * ((S + H*F) * (1/L + T) - (1/L * C + R)))) =
      L * Q + H * (C-S + L*(R-S*T)) := by
  field_simp
  ring

lemma interpolate_local (d : Data P t e) (h : regularAt e j p) (Q : Scalar) :
    interpolate P t e Q p.1 p.2 = top t e j Q p / bot e j p := by
  have hb := bot_pos d j p
  rw [interpolate,window_local d h,eq_div_iff hb.ne',add_mul,mul_right_comm (_/_),
    div_mul_cancel₀ _ hb.ne']
  by_cases he : r j p = size e
  · have hl : L e j p = 0 := by simp [L,he]
    have hc : A P t e p.1 p.2 = loc e j p := (circle_local d he).eq_of_nhds
    rw [← rebuild_extend d,rebuild,change] at hc
    rw [top,bot,hl,← hc]
    ring
  rw [rest,Prod.mk.eta,total_split h,cap_split (size_pos d) h,← rebuild_extend d,rebuild,change]
  exact blend_identity (L := L e j p) (pow_ne_zero 4 (sub_ne_zero.mpr he))

theorem interpolate_analytic (d : Data P t e) (hq : Analytic₂ Q) :
    Analytic₂ (interpolate P t e Q) := by
  intro p
  obtain ⟨j,hj⟩ := some_regular d p
  refine ((top_analytic d hj hq).fun_div (bot_analytic hj) (bot_pos d j p).ne').congr ?_
  filter_upwards [regular_near hj] with z hz using (interpolate_local d hz Q).symm

def reverse : Index ≃ Index where
  toFun j := (-1-j.2,-1-j.1)
  invFun j := (-1-j.2,-1-j.1)
  left_inv := by rintro ⟨u,v⟩; dsimp; ext <;> dsimp <;> omega
  right_inv := by rintro ⟨u,v⟩; dsimp; ext <;> dsimp <;> omega

def exchange : Index ≃ Index where
  toFun j := (j.1,-1-j.2)
  invFun j := (j.1,-1-j.2)
  left_inv := by rintro ⟨u,v⟩; simp
  right_inv := by rintro ⟨u,v⟩; simp

def step : Index ≃ Index where
  toFun j := (j.1-1,j.2)
  invFun j := (j.1+1,j.2)
  left_inv := by rintro ⟨u,v⟩; simp
  right_inv := by rintro ⟨u,v⟩; simp

lemma r_reverse (x y : ℝ) (j : Index) : r j (-x,y) = r (reverse j) (x,y) := by
  simp [r,cx,cy,reverse]; ring

lemma r_exchange (x y : ℝ) (j : Index) : r j (x,y) = r (exchange j) (y,x) := by
  simp [r,cx,cy,exchange]; ring

lemma r_step (x y : ℝ) (j : Index) : r j (x+π,y+π) = r (step j) (x,y) := by
  simp [r,cx,cy,step]; ring

lemma reindex {p q : Point} (σ : Index ≃ Index) (h : ∀ k, r k p = r (σ k) q) (e : ℝ) :
    total (size e) p = total (size e) q ∧ capTotal e p = capTotal e q ∧
    ((∃ k, r k p = size e) ↔ ∃ k, r k q = size e) := by
  refine ⟨?_,?_,?_⟩
  · unfold total
    rw [← σ.tsum_eq (raw (size e) q)]
    exact tsum_congr fun k => by rw [raw,raw,h]
  · unfold capTotal
    rw [← σ.tsum_eq (fun k => raw (size e) q k * loc e k q)]
    exact tsum_congr fun k => by rw [raw,raw,loc,loc,h]
  constructor
  · rintro ⟨k,hk⟩; exact ⟨σ k,(h k).symm.trans hk⟩
  rintro ⟨k,hk⟩; exact ⟨σ.symm k,by rw [h,σ.apply_symm_apply,hk]⟩

lemma window_symm (e : ℝ) : Symmetric (window e) := by
  constructor <;> intro x y <;> unfold window
  · obtain ⟨h,_,w⟩ := reindex reverse (r_reverse x y) e
    rw [w,H_symm.even,h]
  · obtain ⟨h,_,w⟩ := reindex exchange (r_exchange x y) e
    rw [w,H_symm.swap x y,h]
  · obtain ⟨h,_,w⟩ := reindex step (r_step x y) e
    rw [w,H_symm.shift,h]

lemma rest_symm (d : Data P t e) : Symmetric (rest P t e) := by
  constructor <;> intro x y <;> unfold rest
  · obtain ⟨h,v,_⟩ := reindex reverse (r_reverse x y) e
    rw [(extend_symm d).even,H_symm.even,reflect d,h,v]
  · obtain ⟨h,v,_⟩ := reindex exchange (r_exchange x y) e
    rw [(extend_symm d).swap x y,H_symm.swap x y,swap d x y,h,v]
  · obtain ⟨h,v,_⟩ := reindex step (r_step x y) e
    rw [(extend_symm d).shift,H_symm.shift,translate d,h,v]

lemma interpolate_symm (d : Data P t e) (hq : Symmetric Q) :
    Symmetric (interpolate P t e Q) :=
  (extend_symm d).add ((window_symm e).mul (hq.sub (rest_symm d)))

/-- The extension error has a fourth power of the exact Euclidean defining
equation as a factor near every lift of every cap circle. -/
theorem error_factor (d : Data P t e) (hq : Smooth₂ Q) (h : r j p = size e) :
    ∃ B : Point → ℝ, ContDiffAt ℝ ∞ B p ∧
      (fun z : Point => interpolate P t e Q z.1 z.2 - extend P t e z.1 z.2) =ᶠ[𝓝 p]
        (fun z => (r j z - size e)^4 * B z) := by
  have hr := regular_of d h
  refine ⟨fun z => (Q z.1 z.2 - rest P t e z.1 z.2)/bot e j z,
    (hq.contDiffAt.sub (rest_smooth d).contDiffAt).div
      (bot_analytic hr).contDiffAt (bot_pos d j p).ne',?_⟩
  filter_upwards [regular_near hr] with z hz
  rw [interpolate,window_local d hz,L]; ring

end Gases.Approx.Grid

