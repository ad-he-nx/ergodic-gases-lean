module

public import Gases.Models

public import Gases.Fourier

@[expose] public section
/-! The momentum exception in Section 4.2. -/
noncomputable section
namespace Gases.Dynamics
open MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {Φ : ℝ → X → X}

def Nonresonant (μ : Measure X) (Φ : ℝ → X → X) (P : Momentum) : Prop :=
  ∀ n : Mode, n ≠ 0 → -(dot n P) ∉ frequencies μ Φ

theorem product_invariants [IsFiniteMeasure μ] (hp : Preserves μ Φ) (he : InvariantsConstant μ Φ)
    {P : Momentum} (hn : Nonresonant μ Φ P) :
    InvariantsConstant (μ.prod haar) (productAction Φ P) := by
  intro F hm hb hi
  obtain ⟨z,hz⟩ := he (coeff F 0) (coeff_measurable hm 0) (coeff_bound hb 0) (by
    intro t; simpa [dot] using! coeff_eigen hi 0 t)
  have hc : ∀ᵐ x ∂μ, ∀ n : Mode, n ≠ 0 → coeff F n x = 0 := by
    rw [ae_all_iff]
    intro n
    by_cases h : n = 0
    · simp [h]
    · filter_upwards [no_eigenfunction hp (hn n h) (coeff_measurable hm n) (coeff_bound hb n)
        (coeff_eigen hi n)] with x hx using fun _ => hx
  refine ⟨z, (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm measurable_const)).mpr ?_⟩
  filter_upwards [hz,hc] with x hx hxc
  have hm' := hm.comp (measurable_const (a := x) |>.prodMk measurable_id)
  filter_upwards [constant_of_modes (fun s => F (x,s)) hm' (fun s => hb _) hxc] with s hs
  exact hs.trans hx

/-- Every exceptional set listed really is a proper affine line. -/
lemma Line.proper (L : Line) : ∃ P : Momentum, P ∉ L.carrier := by
  by_contra! h
  have he : ∀ P : Momentum, dot L.normal P = L.offset := h
  have h₀ := he 0
  have h₁ := he (fun i => if i = 0 then 1 else 0)
  have h₂ := he (fun i => if i = 1 then 1 else 0)
  simp [dot] at h₀ h₁ h₂
  apply L.nonzero
  funext i
  fin_cases i
  · exact_mod_cast h₁.trans h₀.symm
  · exact_mod_cast h₂.trans h₀.symm

def lines (μ : Measure X) (Φ : ℝ → X → X) : Set Line :=
  Set.range fun z : {n : Mode // n ≠ 0} × ↥(frequencies μ Φ) =>
    (⟨z.1.val,z.1.property,-z.2.val⟩ : Line)

theorem product_outside_lines [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (hp : Preserves μ Φ) (he : InvariantsConstant μ Φ) :
    (lines μ Φ).Countable ∧ ∀ P ∉ ⋃ L ∈ lines μ Φ, L.carrier,
      Preserves (μ.prod haar) (productAction Φ P) ∧
      InvariantsConstant (μ.prod haar) (productAction Φ P) := by
  constructor
  · haveI := (frequencies_countable hp).to_subtype
    exact Set.countable_range _
  intro P hP
  refine ⟨product_preserves hp P,product_invariants hp he ?_⟩
  intro n hn hbad
  apply hP
  have mem : (⟨n, hn, -(-(dot n P))⟩ : Line) ∈ lines μ Φ :=
    ⟨(⟨n,hn⟩,⟨_,hbad⟩),rfl⟩
  exact mem_biUnion mem (neg_neg (dot n P)).symm

end Gases.Dynamics
