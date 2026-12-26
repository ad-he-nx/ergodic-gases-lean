module

public import Gases.AnalyticExterior

@[expose] public section
/-! The open region outside all enlarged disks, in plane coordinates. -/
noncomputable section
namespace Gases.Approx.Grid
open Real Set Filter Topology Pole Surface

def outside (e : ℝ) (p : Point) := ∀ j, 1 + width e < rad e j p

variable {e t : ℝ} {p : Point} {P : Scalar}

lemma outside_iff (d : Data P t e) (p : Point) :
    outside e p ↔ ¬ (cos p.1 * cos p.2 < 0 ∧ 4 * radius e p.1 p.2 ≤ 1 + width e) := by
  constructor
  · rintro h ⟨neg,hr⟩
    obtain ⟨j,hj⟩ := cover_fold e neg
    exact (h j).not_ge (hj.trans_le hr)
  intro h j
  apply lt_of_not_ge
  intro hn
  obtain ⟨hc,he⟩ := zone_fold d (show rad e j p < 2 by
    linarith [zone_le (show zone e j p from hn)])
  exact h ⟨hc,he.trans_le hn⟩

lemma outside_open (d : Data P t e) : IsOpen {p : Point | outside e p} := by
  have E : {p : Point | outside e p} = {p : Point | 0 < cos p.1*cos p.2} ∪
      {p : Point | 1 + width e < 4 * radius e p.1 p.2} := by
    ext p
    simp only [mem_setOf_eq,mem_union,outside_iff d]
    constructor
    · intro h
      rcases lt_or_ge (1+width e) (4 * radius e p.1 p.2) with H|H
      · exact Or.inr H
      have hw : width e ≤ 1/2 := min_le_left _ _
      have hn := product_ne d (show radius e p.1 p.2 ≤ 4 by linarith)
      exact Or.inl ((le_of_not_gt (fun hl => h ⟨hl,H⟩)).lt_of_ne hn.symm)
    rintro (ha|hb) ⟨hl,hr⟩
    · exact ha.not_ge hl.le
    exact hb.not_ge hr
  rw [E]
  exact (isOpen_lt continuous_const product_cont).union
    (isOpen_lt continuous_const (continuous_const.mul (radius_cont e)))

lemma outside_zero (d : Data P t e) : outside e 0 := by
  simp [outside_iff d]

end Gases.Approx.Grid
