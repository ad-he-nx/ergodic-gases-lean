module

public import Gases.New.RingPersistence
public import Gases.New.RingSimultaneous

@[expose] public section
/-! Conditional equilibrium estimates. The entire excursion event has
the same measure on each conserved-angle level. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
variable [NeZero n] {ε : ℝ}

omit [NeZero n] in
lemma Z_cont (k : ℕ) : Continuous (fun p : Gas n => Z p k) := by
  have H (p : Gas n) : Z p k =
      (observable p k 0 : ℂ) + (observable p k (-(π/2)) : ℂ) * Complex.I := by
    have e : Complex.exp (((-(π/2) : ℝ) : ℂ)*Complex.I) = -Complex.I := by
      rw [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,← neg_div]
      exact Complex.exp_neg_pi_div_two_mul_I
    rw [observable_re,observable_re,e]
    apply Complex.ext <;> simp
  simp_rw [H]
  exact (Complex.continuous_ofReal.comp (observable_cont k 0)).add
    ((Complex.continuous_ofReal.comp (observable_cont k (-(π/2)))).mul continuous_const)

def excursion (hk : Small κ) (n : ℕ) [NeZero n] (a T : ℝ) : Set (Gas n) :=
  {p | ∃ t ∈ Icc 0 T, a ≤ max ‖Z (physical hk t p) 1‖ ‖Z (physical hk t p) 2‖}

private lemma closed_times {X : Type*} [TopologicalSpace X] (g : ℝ × X → ℝ)
    (hg : Continuous g) (a T : ℝ) :
    IsClosed {p | ∃ t ∈ Icc 0 T, a ≤ g (t,p)} := by
  let E := {z : X × Icc (0:ℝ) T | a ≤ g (z.2.val,z.1)}
  have hc : IsClosed E := isClosed_le continuous_const (hg.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
  have he : {p | ∃ t ∈ Icc 0 T, a ≤ g (t,p)} = Prod.fst '' E := by
    ext p
    constructor
    · rintro ⟨t,ht,ht'⟩
      exact ⟨(p,⟨t,ht⟩),ht',rfl⟩
    · rintro ⟨⟨p,⟨t,ht⟩⟩,hp,rfl⟩
      exact ⟨t,ht,hp⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace E hc

theorem excursion_closed (hk : Small κ) (a T : ℝ) :
    IsClosed (excursion hk n a T) := by
  have h := (physical_action (n := n) hk).2.2
  exact closed_times _ (((Z_cont 1).comp h).norm.max ((Z_cont 2).comp h).norm) a T

theorem excursion_angle (hk : Small κ) (γ : Angle) (a T : ℝ) :
    conditioned κ n γ (excursion hk n a T) = shellLaw κ n (excursion hk n a T) := by
  rw [conditioned,Measure.map_apply (tune_meas γ) (excursion_closed hk a T).measurableSet]
  congr 1
  ext p
  simp only [mem_preimage,excursion,mem_setOf_eq,tune,physical_rotate,Z_rotate]

theorem conditional_exponential_window (hk : Small κ) (hn : 3 ≤ n) (hε : 0 < ε)
    (γ : Angle) :
    conditioned κ n γ {p | ∃ t ∈ Icc 0 (ε/4 * exp ((n:ℝ)*ε^2/16)),
      2*ε ≤ max ‖Z (physical hk t p) 1‖ ‖Z (physical hk t p) 2‖} ≤
      ENNReal.ofReal (256*exp (-(n:ℝ)*ε^2/16)) :=
  (excursion_angle hk γ (2*ε) (ε/4 * exp ((n:ℝ)*ε^2/16))).trans_le
    (exponential_window hk hn hε)

end Gases.RingGas
