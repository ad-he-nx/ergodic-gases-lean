module

public import Gases.AnalyticGeometry

@[expose] public section
/-! A periodic analytic function with a fourth-order zero along both circles.
An explicit partition by inverse fourth powers removes each apparent pole. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface
open scoped Classical ContDiff
set_option maxHeartbeats 600000
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod
variable {e t a : ℝ} {p : Point} {j : Index} {P Q : Scalar}

def total (a : ℝ) (p : Point) := ∑' k : Index, raw a p k
def capTotal (e : ℝ) (p : Point) := ∑' k : Index, raw (size e) p k * loc e k p
def off (j : Index) := ({j} : Set Index)ᶜ
def regularAt (e : ℝ) (j : Index) (p : Point) := ∀ k ∈ off j, r k p ≠ size e
def L (e : ℝ) (j : Index) (p : Point) := (r j p - size e)^4
def window (e : ℝ) (x y : ℝ) :=
  if ∃ j, r j (x,y) = size e then 0 else
    1 / (1 + H x y ^ 2 * total (size e) (x,y))
def bot (e : ℝ) (j : Index) (p : Point) :=
  L e j p * (1 + H p.1 p.2 ^ 2 * sum (off j) (size e) p) + H p.1 p.2 ^ 2
def rest (P : Scalar) (t e x y : ℝ) :=
  extend P t e x y + H x y *
    (A P t e x y * total (size e) (x,y) - capTotal e (x,y))

lemma regular_of (d : Data P t e) (h : r j p = size e) : regularAt e j p :=
  fun _ hk he => hk (unique d he h)

lemma some_regular (d : Data P t e) (p : Point) : ∃ j, regularAt e j p := by
  by_cases h : ∃ j, r j p = size e
  · obtain ⟨j,hj⟩ := h
    exact ⟨j,regular_of d hj⟩
  exact ⟨0,fun j _ hj => h ⟨j,hj⟩⟩

lemma regular_near (h : regularAt e j p) : ∀ᶠ z in 𝓝 p, regularAt e j z := by
  filter_upwards [(poly_analytic (off j) (size e) p).continuousAt.eventually
    (Units.isOpen.mem_nhds (poly_unit h))] with z hz
  change IsUnit (poly (off j) (size e) z) at hz
  intro k hk he
  let i : off j := ⟨k,hk⟩
  have H := congrArg (fun u : Seq (off j) => u i) (Ring.mul_inverse_cancel _ hz)
  change poly (off j) (size e) z i * _ = (1:ℝ) at H
  rw [poly_at,show r i z = size e from he,sub_self,zero_div,zero_mul] at H
  exact zero_ne_one H

private lemma split_sum {f : Index → ℝ} (h : Summable (fun k : off j => f k)) :
    ∑' k, f k = f j + ∑' k : off j, f k := by
  have H : HasSum (f ∘ Subtype.val : ({j} : Set Index) → ℝ) (f j) := by
    simpa using! (hasSum_fintype (f ∘ Subtype.val : ({j} : Set Index) → ℝ))
  exact (H.add_compl h.hasSum).tsum_eq

lemma total_split (h : regularAt e j p) :
    total (size e) p = raw (size e) p j + sum (off j) (size e) p :=
  split_sum (raw_summable h)

lemma cap_split (ha : 0 < size e) (h : regularAt e j p) :
    capTotal e p = raw (size e) p j * loc e j p + capSum (off j) e p :=
  split_sum (f := fun k => raw (size e) p k * loc e k p) (cap_summable ha h)

lemma sum_nn (s : Set Index) (a : ℝ) (p : Point) : 0 ≤ sum s a p :=
  tsum_nonneg fun _ => by unfold raw; positivity

lemma total_nn (a : ℝ) (p : Point) : 0 ≤ total a p :=
  tsum_nonneg fun _ => by unfold raw; positivity

lemma bot_pos (d : Data P t e) (j : Index) (p : Point) : 0 < bot e j p := by
  have hs := sum_nn (off j) (size e) p
  unfold bot L
  by_cases he : r j p = size e
  · have := circle_weight d he
    positivity
  have := sub_ne_zero.mpr he
  positivity

lemma window_local (d : Data P t e) (h : regularAt e j p) :
    window e p.1 p.2 = L e j p / bot e j p := by
  have hb := bot_pos d j p
  rw [window,Prod.mk.eta]
  split
  next hh =>
    obtain ⟨k,hk⟩ := hh
    have eq : k = j := by by_contra hn; exact h k hn hk
    subst k
    simp [L,hk]
  next hh =>
    have hn : r j p ≠ size e := fun he => hh ⟨j,he⟩
    have hl : L e j p ≠ 0 := pow_ne_zero 4 (sub_ne_zero.mpr hn)
    have ht : 0 < 1 + H p.1 p.2 ^ 2 * total (size e) p := by
      have := total_nn (size e) p; positivity
    rw [div_eq_div_iff ht.ne' hb.ne',total_split h]
    change 1 * bot e j p = L e j p *
      (1 + H p.1 p.2 ^ 2 * (1 / L e j p + sum (off j) (size e) p))
    unfold bot
    field_simp
    ring

lemma L_analytic (e : ℝ) (j : Index) (p : Point) : AnalyticAt ℝ (L e j) p := by
  unfold L r; fun_prop

lemma loc_analytic (ha : 0 < size e) (j : Index) (p : Point) : AnalyticAt ℝ (loc e j) p := by
  have hr := r_nn j p
  have a : AnalyticAt ℝ (fun z => r j z + size e) p := by unfold r; fun_prop
  exact (analyticAt_const.add (analyticAt_const.div a
    (show r j p + size e ≠ 0 by positivity))).rexp'

lemma bot_analytic (h : regularAt e j p) : AnalyticAt ℝ (bot e j) p := by
  have hs := sum_analytic h
  have hh := (H_analytic p).pow 2
  exact ((L_analytic e j p).mul (analyticAt_const.add (hh.mul hs))).add hh

theorem window_analytic (d : Data P t e) : Analytic₂ (window e) := by
  intro p
  obtain ⟨j,hj⟩ := some_regular d p
  refine ((L_analytic e j p).fun_div (bot_analytic hj) (bot_pos d j p).ne').congr ?_
  filter_upwards [regular_near hj] with z hz using (window_local d hz).symm

lemma rest_smooth (d : Data P t e) : Smooth₂ (rest P t e) := by
  rw [Smooth₂,contDiff_iff_contDiffAt]
  intro p
  obtain ⟨j,hj⟩ := some_regular d p
  have hh := (H_analytic p).contDiffAt (n := ∞)
  have hc := (capSum_analytic (size_pos d) hj).contDiffAt (n := ∞)
  have hs := (sum_analytic hj).contDiffAt (n := ∞)
  have hf := (extend_smooth d).contDiffAt (x := p)
  have ha := (A_smooth d).contDiffAt (x := p)
  by_cases he : r j p = size e
  · refine (hf.add (hh.mul ((ha.mul hs).sub hc))).congr_of_eventuallyEq ?_
    filter_upwards [regular_near hj,circle_local d he] with z hz hz'
    change extend P t e z.1 z.2 + H z.1 z.2 *
      (A P t e z.1 z.2 * total (size e) z - capTotal e z) =
      extend P t e z.1 z.2 + H z.1 z.2 *
      (A P t e z.1 z.2 * sum (off j) (size e) z - capSum (off j) e z)
    change A P t e z.1 z.2 = loc e j z at hz'
    rw [total_split hz,cap_split (size_pos d) hz,hz']
    ring
  have hw : AnalyticAt ℝ (fun z => raw (size e) z j) p :=
    analyticAt_const.div (L_analytic e j p) (pow_ne_zero 4 (sub_ne_zero.mpr he))
  have hs' := (hw.add (sum_analytic hj)).contDiffAt (n := ∞)
  have hc' := ((hw.mul (loc_analytic (size_pos d) j p)).add
    (capSum_analytic (size_pos d) hj)).contDiffAt (n := ∞)
  refine (hf.add (hh.mul ((ha.mul hs').sub hc'))).congr_of_eventuallyEq ?_
  filter_upwards [regular_near hj] with z hz
  rw [rest,Prod.mk.eta,total_split hz,cap_split (size_pos d) hz]
  rfl

end Gases.Approx.Grid

