module

public import Gases.New.ScatterLaw
public import Gases.New.ScatterModels
public import Gases.New.ScatterStability

@[expose] public section
noncomputable section
namespace Gases.RingGas.Scattering
open MeasureTheory Set Real Filter Metric Maxwell
open scoped ENNReal NNReal Topology BoundedContinuousFunction ContDiff
set_option maxHeartbeats 145000
variable {κ ε t s r u : ℝ} {n : ℕ} {μ : Measure Particle}

namespace Data
variable [NeZero n] (h : Data κ ε) (P : Transport n (freeLaw ε 0)) (p : Gas n)

def price (t : ℝ) : ℝ :=
  (P.push (h.profile_space t).measurable).price (physical h.small t p)

def particles : Solution (joint P) κ :=
  haveI := freeLaw_prob h.unit 0
  finite P h.small p

lemma price_total (t : ℝ) :
    h.price P p t = (h.particles P p).total (h.continuum P) 1 t := by
  haveI := freeLaw_prob h.unit 0
  let A := h.particles P p
  let B := h.continuum P
  have hi := (A.goodX B).int t
  have hj := (A.goodV B).int t
  rw [Solution.total,one_mul,mean,mean,←integral_add hi hj,joint_cost P (fun z => A.dxErr B t z + A.dvErr B t z) (hi.add hj),price,Transport.price]
  congr 1
  ext i
  let q := label (physical h.small t p) i
  have hc : Continuous (cost q) := by unfold cost;fun_prop
  change (∫ y, cost q y ∂((P.row i).map (h.profile t))) =
    ∫ y, dist q.1 (h.profile t y).1 + |q.2 - (h.profile t y).2| ∂P.row i
  rw [integral_map (h.profile_space t).measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [cost,Real.dist_eq]

lemma price_grow (ht : 0 ≤ t) :
    h.price P p t ≤ h.price P p 0 * exp t := by
  haveI := freeLaw_prob h.unit 0
  rw [h.price_total,h.price_total]
  exact Solution.forward (h.particles P p) (h.continuum P) h.small ht

lemma price_back (ht : 0 ≤ t) :
    h.price P p 0 ≤ 3 * h.price P p t * exp (t/3) := by
  haveI := freeLaw_prob h.unit 0
  rw [h.price_total,h.price_total]
  exact Solution.backward (h.particles P p) (h.continuum P) h.small ht

lemma price_zero :
    h.price P p 0 = (P.push (h.profile_space 0).measurable).price p := by
  rw [price,(physical_action h.small).1]

lemma near_law (t : ℝ) {d : ℝ} (hd : wasserstein (h.law t) (physical h.small t p) < d) :
    ∃ Q : Transport n (freeLaw ε 0), h.price Q p t < d := by
  haveI := freeLaw_prob h.unit 0
  have H : ∃ Q : Transport n (h.law t), Q.price (physical h.small t p) < d :=
    exists_lt_of_ciInf_lt hd
  obtain ⟨Q,hQ⟩ := H
  obtain ⟨R,rfl⟩ := Transport.lift (h.profile_space t).measurable Q
  exact ⟨R,hQ⟩

lemma forward (ht : 0 ≤ t) {d : ℝ} (hd : wasserstein h.initial p < d) :
    wasserstein (h.law t) (physical h.small t p) < d*exp t := by
  obtain ⟨Q,hQ⟩ := h.near_law p 0 (d:=d) (by rw [(physical_action h.small).1];exact hd)
  exact (wasserstein_le (Q.push (h.profile_space t).measurable) _).trans_lt
    ((h.price_grow Q p ht).trans_lt (mul_lt_mul_of_pos_right hQ (exp_pos _)))

lemma backward (ht : 0 ≤ t) {d : ℝ} (hd : wasserstein (freeLaw ε t) (physical h.small t p) < d) :
    wasserstein h.initial p < 3*(d+2*(κ*ε)*exp (-t))*exp (t/3) := by
  obtain ⟨Q,hQ⟩ := h.near_law p t ((h.compare t _).trans_lt (add_lt_add_left hd _))
  have hl := h.price_back Q p ht
  rw [h.price_zero] at hl
  apply (wasserstein_le (Q.push (h.profile_space 0).measurable) p).trans_lt
  exact hl.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hQ (by norm_num)) (exp_pos _))

end Data
end Gases.RingGas.Scattering

