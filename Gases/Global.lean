module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! A continuous global flow for a bounded, globally Lipschitz vector field.
The Picard ball can be enlarged to cover any finite time interval. -/
noncomputable section
namespace Gases.ODE
open Set Filter Topology Metric
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure CompleteFlow (f : E → E) (Φ : ℝ → E → E) : Prop where
  start : ∀ x, Φ 0 x = x
  motion : ∀ x t, HasDerivAt (fun s => Φ s x) (f (Φ t x)) t
  action : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x
  joint : Continuous (fun z : ℝ × E => Φ z.1 z.2)
  unique : ∀ {γ : ℝ → E}, (∀ t, HasDerivAt γ (f (γ t)) t) → ∀ t, γ t = Φ t (γ 0)

structure Controlled (f : E → E) : Prop where
  bound : ∃ L : ℝ≥0, ∀ x, ‖f x‖ ≤ L
  lip : ∃ K : ℝ≥0, LipschitzWith K f

variable {f : E → E} {Φ : ℝ → E → E}

lemma CompleteFlow.period (flow : CompleteFlow f Φ) {v : E} (h : Function.Periodic f v) (t : ℝ)
    (x : E) : Φ t (x+v) = Φ t x + v := by
  let γ := fun s => Φ s x + v
  have H (s : ℝ) : HasDerivAt γ (f (γ s)) s := by
    unfold γ
    rw [h _]
    exact (flow.motion x s).add_const _
  simpa only [γ,flow.start] using! (flow.unique H t).symm

lemma Controlled.matching (hf : Controlled f) {u v : ℝ → E} {R S t : ℝ}
    (hu : ∀ s ∈ Ioo (-R) R, HasDerivAt u (f (u s)) s)
    (hv : ∀ s ∈ Ioo (-S) S, HasDerivAt v (f (v s)) s)
    (h : u 0 = v 0) (ht : |t| < R) (ht' : |t| < S) : u t = v t := by
  obtain ⟨K,hK⟩ := hf.lip
  have hm := lt_min ht ht'
  have hp := (abs_nonneg t).trans_lt hm
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ)
    (fun _ _ => hK.lipschitzOnWith)
    (show (0:ℝ) ∈ Ioo (-min R S) (min R S) from ⟨neg_lt_zero.mpr hp,hp⟩)
    (fun s hs => ⟨hu s ⟨(neg_le_neg (min_le_left R S)).trans_lt hs.1,
      hs.2.trans_le (min_le_left R S)⟩,trivial⟩)
    (fun s hs => ⟨hv s ⟨(neg_le_neg (min_le_right R S)).trans_lt hs.1,
      hs.2.trans_le (min_le_right R S)⟩,trivial⟩) h (abs_lt.mp hm)

variable [CompleteSpace E]
lemma Controlled.windows (hf : Controlled f) (R : ℝ) (x : E) :
    ∃ (α : E → ℝ → E) (L : ℝ≥0), (∀ y ∈ closedBall x 1, α y 0 = y) ∧
      (∀ y ∈ closedBall x 1, ∀ t ∈ Ioo (-|R|) |R|, HasDerivAt (α y) (f (α y t)) t) ∧
      ∀ t ∈ Ioo (-|R|) |R|, LipschitzOnWith L (fun y => α y t) (closedBall x 1) := by
  obtain ⟨K,hK⟩ := hf.lip
  obtain ⟨B,hB⟩ := hf.bound
  let z : Icc (-|R|) |R| := ⟨0,neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  let a : ℝ≥0 := B * ‖R‖₊ + 1
  have pic : IsPicardLindelof (fun _ => f) z x a 1 B K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ y _ => hB y,?_⟩
    simp [z,a,Real.norm_eq_abs]
  obtain ⟨α,hα,L,hL⟩ := pic.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  simp only [NNReal.coe_one] at hα hL
  exact ⟨α,L,fun y hy => (hα y hy).1,fun y hy t ht =>
    ((hα y hy).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2),
    fun t ht => hL t (Ioo_subset_Icc_self ht)⟩

theorem Controlled.global (hf : Controlled f) : ∃ Φ, CompleteFlow f Φ := by
  choose α L init sol lip using hf.windows
  let R (t : ℝ) := |t| + 1
  have ht (t : ℝ) : |t| < |R t| := (lt_add_one _).trans_le (le_abs_self _)
  let A (t : ℝ) (x : E) := α (R t) x x t
  have hx (x : E) : x ∈ closedBall x 1 := mem_closedBall_self zero_le_one
  have matches' (r : ℝ) (x y : E) (hy : y ∈ closedBall x 1)
      (t : ℝ) (h : t ∈ Ioo (-|r|) |r|) : A t y = α r x y t :=
    hf.matching (sol (R t) y y (hx y)) (sol r x y hy)
      ((init _ y y (hx y)).trans (init r x y hy).symm) (ht _) (abs_lt.mpr h)
  have start (x : E) : A 0 x = x := init _ _ x (hx _)
  have motion (x : E) (t : ℝ) : HasDerivAt (fun s => A s x) (f (A t x)) t := by
    have mem : t ∈ Ioo (-|R t|) |R t| := abs_lt.mp (ht t)
    rw [matches' _ x x (hx x) _ mem]
    apply (sol _ _ _ (hx x) t mem).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds mem] with s h using matches' _ _ _ (hx x) s h
  have unique {γ : ℝ → E} (g : ∀ s, HasDerivAt γ (f (γ s)) s) (t : ℝ) : γ t = A t (γ 0) :=
    hf.matching (u := γ) (v := fun s => A s (γ 0)) (fun s _ => g s)
      (fun s _ => motion _ s) (start _).symm (ht t) (ht t)
  refine ⟨A,start,motion,?_,?_,unique⟩
  · intro s t x
    have g (a : ℝ) : HasDerivAt (fun r => A (r+t) x) (f (A (a+t) x)) a := by
      simpa using! (motion x (a+t)).scomp a ((hasDerivAt_id' a).add_const t)
    simpa using! (unique g s).symm
  · refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨t,x⟩
    have mem : t ∈ Ioo (-|R t|) |R t| := abs_lt.mp (ht t)
    let B := fun z : ℝ × E => (L (R t) x : ℝ)*dist z.2 x + dist (A z.1 x) (A t x)
    have hax : ContinuousAt (fun z : ℝ × E => A z.1 x) (t,x) :=
      (motion x t).continuousAt.comp (x := (t,x)) (f := Prod.fst) continuousAt_fst
    have hc : ContinuousAt B (t,x) :=
      (continuousAt_const.mul (continuousAt_snd.dist continuousAt_const)).add
        (hax.dist continuousAt_const)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hb : ∀ᶠ z in 𝓝 (t,x), B z < ε := hc.eventually (gt_mem_nhds (by simpa [B] using! hε))
    filter_upwards [hb,continuousAt_snd (closedBall_mem_nhds x zero_lt_one),
      continuousAt_fst (isOpen_Ioo.mem_nhds mem)] with z hz hy hs
    refine lt_of_le_of_lt ((dist_triangle _ (A z.1 x) _).trans (add_le_add_left ?_ _)) hz
    rw [matches' _ _ _ hy _ hs,matches' _ _ _ (hx x) _ hs]
    exact (lip _ _ _ hs).dist_le_mul _ hy _ (hx x)
end Gases.ODE
