module

public import Gases.Jacobi

@[expose] public section
/-! A cone criterion with no symmetry assumption on the parametrization.
A strictly increasing rotational field suffices if curvature varies in
the opposite direction to the field's sign. -/
noncomputable section
namespace Gases.BG
open Set Filter Topology
variable {a b : ℝ} {S R k J D : ℝ → ℝ}

structure Passage (a b : ℝ) (k S R : ℝ → ℝ) : Prop where
  time : a < b
  sol : ∀ x ∈ Icc a b, Field k S R x
  inc : ∀ x ∈ Ioo a b, 0 < R x
  inwards : S a < 0
  outwards : 0 < S b
  flat : R a = 0 ∧ R b = 0
  edge : k a = 0 ∧ k b = 0
  smooth : ∀ x ∈ Icc a b, HasDerivAt k (deriv k x) x
  sign : ∀ x ∈ Ioo a b, deriv k x * S x ≤ 0
  strict : ∃ x ∈ Ioo a b, deriv k x * S x < 0

lemma Passage.increasing (p : Passage a b k S R) : StrictMonoOn S (Icc a b) := by
  intro x hx y hy hxy
  exact incr hxy (fun z hz => (p.sol z (Icc_subset_Icc hx.1 hy.2 hz)).1)
    (fun z hz => p.inc z ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩)

lemma Passage.positive (p : Passage a b k S R) (hj : ∀ x ∈ Icc a b, Field k J D x)
    (ja : 0 < J a) (jb : 0 < J b) (db : D b < 0) : ∀ x ∈ Ioo a b, 0 < J x := by
  have hw : ∀ x ∈ Icc a b, 0 < R x * J x - S x * D x := by
    intro x hx
    have sub := Icc_subset_Icc hx.1 (le_refl b)
    rw [wronskian hx.2 (fun z hz => p.sol z (sub hz)) (fun z hz => hj z (sub hz)),
      p.flat.2, zero_mul, zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg p.outwards db)
  have dec : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u < v →
      (∀ z ∈ Icc u v, S z ≠ 0) → J v / S v ≤ J u / S u := by
    intro u hu v hv huv ns
    have sub := Icc_subset_Icc hu.1 hv.2
    apply decr (f := J / S) (g := fun y => (D y * S y - J y * R y) / S y ^ 2) huv
    · exact fun y hy => (hj y (sub hy)).1.div (p.sol y (sub hy)).1 (ns y hy)
    · intro y hy
      exact div_nonpos_of_nonpos_of_nonneg
        (by linarith [hw y (sub (Ioo_subset_Icc_self hy))]) (sq_nonneg _)
  intro x hx
  have h := Ioo_subset_Icc_self hx
  rcases lt_trichotomy (S x) 0 with l|e|g
  · have d := dec a (left_mem_Icc.mpr p.time.le) x h hx.1 (fun z hz =>
      ((p.increasing.monotoneOn ⟨hz.1,hz.2.trans h.2⟩ h hz.2).trans_lt l).ne)
    have neg := d.trans_lt (div_neg_of_pos_of_neg ja p.inwards)
    exact (div_lt_iff_of_neg l).mp neg |>.trans_eq' (zero_mul _)
  · have w := hw x h
    rw [e,zero_mul,sub_zero] at w
    exact pos_of_mul_pos_right w (p.inc x hx).le
  · have d := dec x h b (right_mem_Icc.mpr p.time.le) hx.2 (fun z hz =>
      (g.trans_le (p.increasing.monotoneOn h ⟨h.1.trans hz.1,hz.2⟩ hz.1)).ne')
    exact (div_pos_iff_of_pos_right g).mp ((div_pos jb p.outwards).trans_le d)

lemma Passage.contradiction (p : Passage a b k S R) (hj : ∀ x ∈ Icc a b, Field k J D x)
    (ja : 0 < J a) (jb : 0 < J b) (db : D b < 0) : False := by
  have hp := p.positive hj ja jb db
  let E := fun x => R x * D x + k x * S x * J x
  let dE := fun x => deriv k x * S x * J x
  have ed : ∀ x ∈ Icc a b, HasDerivAt E (dE x) x :=
    fun x hx => energy (p.sol x hx) (hj x hx) (p.smooth x hx)
  have dn : ∀ x ∈ Ioo a b, dE x ≤ 0 :=
    fun x hx => mul_nonpos_of_nonpos_of_nonneg (p.sign x hx) (hp x hx).le
  have ea : E a = 0 := by simp [E, p.edge.1, p.flat.1]
  have eb : E b = 0 := by simp [E, p.edge.2, p.flat.2]
  have ez : ∀ x ∈ Ioo a b, E x = 0 := by
    intro x hx
    have upper := decr hx.1 (fun z hz => ed z ⟨hz.1,hz.2.trans hx.2.le⟩)
      (fun z hz => dn z ⟨hz.1,hz.2.trans hx.2⟩)
    have lower := decr hx.2 (fun z hz => ed z ⟨hx.1.le.trans hz.1,hz.2⟩)
      (fun z hz => dn z ⟨hx.1.trans hz.1,hz.2⟩)
    exact le_antisymm (upper.trans_eq ea) (eb.symm.trans_le lower)
  obtain ⟨x,hx,hk⟩ := p.strict
  have nz : dE x < 0 := mul_neg_of_neg_of_pos hk (hp x hx)
  have ev : (fun _ => (0:ℝ)) =ᶠ[𝓝 x] E := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz using (ez z hz).symm
  exact nz.ne (((ed x (Ioo_subset_Icc_self hx)).congr_of_eventuallyEq ev).unique
    (hasDerivAt_const _ _))

/-- Passage monotonicity, also for arcs with unequal times on either side
of their turning point. -/
theorem Passage.transfer (p : Passage a b k S R) (hj : ∀ x ∈ Icc a b, Field k J D x) :
    J a * D a ≤ J b * D b := by
  by_contra! h
  have w := wronskian p.time.le p.sol hj
  rw [p.flat.1,p.flat.2,zero_mul,zero_mul,zero_sub,zero_sub,neg_inj] at w
  have nz : D b ≠ 0 := by
    intro e
    rw [e,mul_zero] at w
    rw [e,(mul_eq_zero.mp w).resolve_left p.inwards.ne] at h
    simp at h
  let c := D b * (J b - J a)
  let d := D b * (S b - S a)
  have hs : ∀ x ∈ Icc a b, Field k (fun y => c*S y - d*J y) (fun y => c*R y - d*D y) x := by
    intro x hx
    obtain ⟨s,r⟩ := p.sol x hx
    obtain ⟨j,l⟩ := hj x hx
    constructor
    · exact (s.const_mul c).sub (j.const_mul d)
    · convert! (r.const_mul c).sub (l.const_mul d) using 1
      ring
  have ja : 0 < c * S a - d * J a := by
    calc
      0 < (-S a) * (J a * D a - J b * D b) := mul_pos (neg_pos.mpr p.inwards) (sub_pos.mpr h)
      _ = c * S a - d * J a := by unfold c d; linarith [congrArg (fun z => J a*z) w]
  have jb : c * S b - d * J b = c * S a - d * J a := by unfold c d; ring
  apply p.contradiction hs ja (jb.symm ▸ ja)
  simp only [p.flat.2, mul_zero, zero_sub]
  apply neg_neg_of_pos
  unfold d
  rw [mul_right_comm, ← sq]
  exact mul_pos (sq_pos_of_ne_zero nz) (sub_pos.mpr (p.inwards.trans p.outwards))

end Gases.BG
