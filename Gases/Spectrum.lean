module

public import Gases.Models

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Countability of the eigenfrequencies of a measure-preserving flow.
At time π/(u-v) the two phases are opposite. This gives a direct metric
separation argument in L² without spectral decomposition. -/
noncomputable section
namespace Gases.Dynamics
open MeasureTheory Set Filter
open scoped ENNReal

def phase (u t : ℝ) : ℂ := Complex.exp ((↑(u*t) : ℂ) * Complex.I)
lemma norm_phase (u t : ℝ) : ‖phase u t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] lemma phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]

lemma opposite {u v : ℝ} (h : u ≠ v) : ∃ t : ℝ, phase v t = -phase u t := by
  let t := Real.pi / (v-u)
  have he : v*t = Real.pi + u*t := by
    have hn := sub_ne_zero.mpr h.symm
    unfold t
    field_simp
    ring
  refine ⟨t,?_⟩
  rw [phase, phase, he, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {Φ : ℝ → X → X}

/-- Ergodicity expressed through bounded invariant measurable functions.
Invariance is up to a possibly different null set at each real time. -/
def InvariantsConstant (μ : Measure X) (Φ : ℝ → X → X) : Prop :=
  ∀ F : X → ℂ, Measurable F → (∀ x, ‖F x‖ ≤ 1) →
    (∀ t, ∀ᵐ x ∂μ, F (Φ t x) = F x) → ∃ z, ∀ᵐ x ∂μ, F x = z

def Eigen (μ : Measure X) (Φ : ℝ → X → X) (u : ℝ) (F : Lp ℂ 2 μ) : Prop :=
  ∀ t, ∀ᵐ x ∂μ, F (Φ t x) = phase u t * F x

def frequencies (μ : Measure X) (Φ : ℝ → X → X) : Set ℝ :=
  {u | ∃ F : Lp ℂ 2 μ, F ≠ 0 ∧ Eigen μ Φ u F}

variable {u v : ℝ} {F G : Lp ℂ 2 μ}
lemma Eigen.pull (h : Eigen μ Φ u F) (hp : Preserves μ Φ) (t : ℝ) :
    Lp.compMeasurePreserving _ (hp t) F = phase u t • F := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving F (hp t), Lp.coeFn_smul (phase u t) F, h t]
    with x h₁ h₂ h₃
  rw [h₁,h₂]; exact h₃

lemma Eigen.separated (h : Eigen μ Φ u F) (j : Eigen μ Φ v G) (hp : Preserves μ Φ)
    (huv : u ≠ v) : ‖F‖ ≤ dist F G := by
  obtain ⟨t,ht⟩ := opposite huv
  have he := (Lp.isometry_compMeasurePreserving (hp t)).dist_eq F G
  rw [h.pull hp t, j.pull hp t, ht, neg_smul, dist_eq_norm, sub_neg_eq_add, ← smul_add,
    norm_smul,norm_phase,one_mul] at he
  have hn := norm_add_le (F+G) (F-G)
  rw [show F+G+(F-G) = (2:ℝ) • F by rw [two_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), he, ← dist_eq_norm] at hn
  linarith

theorem frequencies_countable [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)] (hp : Preserves μ Φ) :
    (frequencies μ Φ).Countable := by
  classical
  let I := ↥(frequencies μ Φ)
  choose f nz eig using (fun i : I => show ∃ F : Lp ℂ 2 μ, F ≠ 0 ∧ Eigen μ Φ i F from i.property)
  let balls := fun i : I => Metric.ball (f i) (‖f i‖ / 3)
  have pair : Pairwise (fun i j => Disjoint (balls i) (balls j)) := by
    intro i j hij
    have ne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have h₁ := (eig i).separated (eig j) hp ne
    have h₂ := (eig j).separated (eig i) hp ne.symm
    rw [dist_comm] at h₂
    apply Set.disjoint_left.mpr
    intro x hx hy
    have dx := Metric.mem_ball.mp hx
    have dy := Metric.mem_ball.mp hy
    rw [dist_comm] at dx
    linarith [dist_triangle (f i) x (f j), norm_pos_iff.mpr (nz i)]
  exact Set.countable_coe_iff.mp
    (pair.countable_of_isOpen_disjoint (s := balls) (fun _ => Metric.isOpen_ball)
      (fun i => ⟨f i,Metric.mem_ball_self (div_pos (norm_pos_iff.mpr (nz i)) (by norm_num))⟩))

lemma no_eigenfunction [IsFiniteMeasure μ] (hp : Preserves μ Φ)
    (hu : u ∉ frequencies μ Φ) {f : X → ℂ} (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (he : ∀ t, ∀ᵐ x ∂μ, f (Φ t x) = phase u t * f x) : ∀ᵐ x ∂μ, f x = 0 := by
  have hL : MemLp f 2 μ := MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have eq := hL.coeFn_toLp
  have hz : hL.toLp f = 0 := by
    by_contra hn
    apply hu
    refine ⟨hL.toLp f,hn,?_⟩
    intro t
    filter_upwards [(hp t).quasiMeasurePreserving.ae eq,eq,he t] with x hx hxe hxt
    rw [hx,hxe,hxt]
  rw [hz] at eq
  exact eq.symm.trans (Lp.coeFn_zero ℂ 2 μ)

end Gases.Dynamics
