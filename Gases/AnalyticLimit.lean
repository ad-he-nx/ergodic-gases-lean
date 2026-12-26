module

public import Gases.Jacobi
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section
/-! Compactness for bounded families of scalar equations on a common time
interval. An ultrafilter keeps the same subsequence choice for all components.
Only interior points require passage to a derivative. -/
noncomputable section
namespace Gases.Approx.Limit
open Set Filter Topology
set_option maxHeartbeats 600000
abbrev I := Icc (0:ℝ) 1
abbrev Io := Ioo (0:ℝ) 1
abbrev Curve := ℝ → ℝ
abbrev Family := ℕ → Curve

def U : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
instance : NeBot U := by unfold U; infer_instance

lemma U_le : U ≤ atTop := Ultrafilter.of_le atTop
def pick (f : ℕ → ℝ) := limUnder U f

lemma pick_Icc {a b : ℝ} {f : ℕ → ℝ} (h : ∀ n, f n ∈ Icc a b) :
    Tendsto f U (𝓝 (pick f)) ∧ pick f ∈ Icc a b := by
  obtain ⟨x,hx,H⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds'
    (Ultrafilter.map f (Ultrafilter.of atTop)) (show ∀ᶠ n in U, f n ∈ Icc a b from
      Eventually.of_forall h)
  have he : Tendsto f U (𝓝 x) := H
  have hp := tendsto_nhds_limUnder ⟨x,he⟩
  exact ⟨hp,by unfold pick; rw [← tendsto_nhds_unique he hp]; exact hx⟩

def take (f : Family) (x : ℝ) := pick (fun n => f n x)

structure Bound (f : Family) : Prop where
  bd : ∃ C : ℝ, ∀ n x, x ∈ I → |f n x| ≤ C
  lip : ∃ L > (0:ℝ), ∀ n x, x ∈ I → ∀ y, y ∈ I → |f n y - f n x| ≤ L*|y-x|

variable {f g : Family} {x y : ℝ} {D : Curve} {B : ℝ}

lemma bound_of_deriv (hf : ∃ C : ℝ, ∀ n x, x ∈ I → |f n x| ≤ C) (hp : 0 < B)
    (hd : ∀ n x, x ∈ I → HasDerivAt (f n) (g n x) x)
    (hg : ∀ n x, x ∈ I → |g n x| ≤ B) : Bound f := by
  refine ⟨hf,B,hp,?_⟩
  intro n x hx y hy
  have aux {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (l : x < y) :
      |f n y - f n x| ≤ B*|y-x| := by
    obtain ⟨t,ht,eq⟩ := BG.slope l (fun t h => hd n t (Icc_subset_Icc hx.1 hy.2 h))
    have h := hg n t (Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self ht))
    rw [eq,abs_div] at h
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr l.ne'))).mp h
  rcases lt_trichotomy x y with l|h|l
  · exact aux hx hy l
  · simp [h]
  rw [abs_sub_comm,abs_sub_comm y x]; exact aux hy hx l

lemma Bound.point (h : Bound f) (hx : x ∈ I) :
    Tendsto (fun n => f n x) U (𝓝 (take f x)) := by
  obtain ⟨C,hC⟩ := h.bd
  exact (pick_Icc (a := -C) (b := C) (f := fun n => f n x)
    (fun n => abs_le.mp (hC n x hx))).1

lemma Bound.lipschitz (h : Bound f) :
    ∃ L > (0:ℝ), ∀ x ∈ I, ∀ y ∈ I, |take f y - take f x| ≤ L*|y-x| := by
  obtain ⟨L,hL,hl⟩ := h.lip
  exact ⟨L,hL,fun x hx y hy => le_of_tendsto
    ((h.point hy).sub (h.point hx)).abs (Eventually.of_forall (fun n => hl n x hx y hy))⟩

lemma Bound.cont (h : Bound f) : ContinuousOn (take f) I := by
  obtain ⟨L,hL,hl⟩ := h.lipschitz
  rw [Metric.continuousOn_iff]
  intro x hx ε he
  refine ⟨ε/L,by positivity,?_⟩
  intro y hy hδ
  rw [Real.dist_eq]
  rw [Real.dist_eq] at hδ
  exact (hl x hx y hy).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hδ)

lemma Bound.moving {α : Type} {l : Filter α} {n : α → ℕ} {t : α → ℝ} (h : Bound f)
    (hn : Tendsto n l U) (ht : Tendsto t l (𝓝 x)) (hx : x ∈ I) (hh : ∀ᶠ z in l, t z ∈ I) :
    Tendsto (fun z => f (n z) (t z)) l (𝓝 (take f x)) := by
  obtain ⟨L,hL,hl⟩ := h.lip
  have H := (h.point hx).comp hn
  rw [Metric.tendsto_nhds] at ht H ⊢
  intro ε he
  filter_upwards [hh,H (ε/2) (by positivity),ht (ε/2/L) (by positivity)] with z hz ha hb
  simp only [Function.comp_apply,Real.dist_eq] at ha hb ⊢
  have h₁ := (hl (n z) x hx (t z) hz).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hb : L*|t z-x| < ε/2)
  exact (abs_sub_le _ (f (n z) x) _).trans_lt (by linarith)

abbrev tube (x : ℝ) := U ×ˢ 𝓝 x
def Near (g : Family) (D : Curve) :=
  ∀ x ∈ Io, Tendsto (fun z : ℕ × ℝ => g z.1 z.2) (tube x) (𝓝 (D x))

lemma in_tube (hx : x ∈ Io) : ∀ᶠ z : ℕ × ℝ in tube x, z.2 ∈ I :=
  tendsto_snd.eventually (Icc_mem_nhds hx.1 hx.2)

lemma Bound.near (h : Bound f) : Near f (take f) := fun _ hx =>
  h.moving tendsto_fst tendsto_snd (Ioo_subset_Icc_self hx) (in_tube hx)

lemma Bound.deriv (h : Bound f) (hg : Near g D) (hc : ContinuousOn D Io)
    (hd : ∀ n x, x ∈ I → HasDerivAt (f n) (g n x) x)
    (hx : x ∈ Io) : HasDerivAt (take f) (D x) x := by
  apply hasDerivAt_of_tendstoUniformlyOnFilter (l := U) (f := f) (f' := g) (g' := D)
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro ε he
    have H := (hc.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.comp
      (tendsto_snd : Tendsto Prod.snd (tube x) (𝓝 x))
    have H' := H.dist (hg x hx)
    rw [dist_self] at H'
    exact H'.eventually (gt_mem_nhds he)
  · filter_upwards [in_tube hx] with z hz using hd z.1 z.2 hz
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz using h.point hz

end Gases.Approx.Limit

