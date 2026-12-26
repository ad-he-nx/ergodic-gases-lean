module

public import Gases.New.MaxwellDyadicKernel

@[expose] public section
/-! Pairing the two signs of a velocity increment permits an exact
translation of the detector. The spatial shift may be large. Haar
invariance removes it, leaving only the velocity displacement. -/
noncomputable section
namespace Gases.RingGas.Maxwell.Dyadic
open MeasureTheory Set Real Filter Metric ProbabilityTheory
open scoped ENNReal NNReal Topology

variable (F : Probe) (t u : ℝ)

def origin := F.eval (((t*u:ℝ):Angle),u)
def displaced : Probe where
  eval p := F.eval (p.1 + ((t*u:ℝ):Angle),p.2+u) - origin F t u
  lip p q := by
    rw [sub_sub_sub_cancel_right]
    apply (F.lip _ _).trans_eq
    simp [cost]
  anchor := by simp [origin]

lemma displaced_bound :
    |target (displaced F t u) + origin F t u - target F| ≤ |u| := by
  let G (p : Particle) := F.eval (p.1+((t*u:ℝ):Angle),p.2+u)
  let H (p : Particle) := F.eval (p.1+((t*u:ℝ):Angle),p.2)
  have he : MeasurePreserving
      (fun p : Particle => (p.1+((t*u:ℝ):Angle),p.2)) equilibrium equilibrium := by
    refine ⟨by fun_prop,?_⟩
    change (angular.prod normal).map (Prod.map (· + ((t*u:ℝ):Angle)) id) = _
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id,Measure.map_id,
      map_add_right_eq_self angular]
    rfl
  have hh : Integrable H equilibrium :=
    (he.integrable_comp (eval_i F).aestronglyMeasurable).mpr (eval_i F)
  have hg : Integrable G equilibrium := by
    have hu := (eval_i (displaced F t u)).add (integrable_const (origin F t u))
    exact hu.congr (ae_of_all _ fun p => sub_add_cancel _ _)
  have h₁ : target F = ∫ p, H p ∂equilibrium := by
    change ∫ p, F.eval p ∂equilibrium = _
    have h := integral_map (f := F.eval) he.aemeasurable F.cont.aestronglyMeasurable
    rw [he.map_eq] at h
    exact h
  have h₂ : target (displaced F t u) + origin F t u = ∫ p, G p ∂equilibrium := by
    change (∫ p, G p - origin F t u ∂equilibrium) + origin F t u = _
    rw [integral_sub hg (integrable_const _),integral_const,probReal_univ,one_smul,sub_add_cancel]
  rw [h₂,h₁,←integral_sub hg hh,←Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := equilibrium) (f := fun p => G p-H p)
    (C := |u|) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      apply (F.lip _ _).trans_eq
      simp [cost])
  simpa only [probReal_univ,mul_one] using! h

lemma rack_shift (v : ℝ) (x : Angle) :
    rack (stream F t (v+u)) x =
      rack (stream (displaced F t u) t v) x + origin F t u := by
  have he (y : Angle) :
      stream (displaced F t u) t v y = stream F t (v+u) y - origin F t u := by
    simp [stream,displaced,mul_add,add_assoc]
  simp only [rack,he]
  ring

lemma duo_shift (v : ℝ) (x : Angle) :
    (duo F t (v+u) x + duo F t (v-u) x)/2 =
      (duo (displaced F t u) t v x + duo (displaced F t (-u)) t v x)/2 +
      (origin F t u + origin F t (-u))/2 := by
  unfold duo
  rw [sub_eq_add_neg,neg_add,neg_add,neg_neg,
    rack_shift F t u v,rack_shift F t (-u) (-v),rack_shift F t (-u) v,rack_shift F t u (-v)]
  ring

lemma response_shift (a v : ℝ) :
    (response F a t (v+u) + response F a t (v-u))/2 =
      (response (displaced F t u) a t v + response (displaced F t (-u)) a t v)/2 +
      (origin F t u + origin F t (-u))/2 := by
  let c := (origin F t u + origin F t (-u))/2
  have hi (P : Probe) (v : ℝ) : Integrable (fun x => density a x * duo P t v x) angular :=
    ang_i ((density_cont a).mul (duo_cont P t v))
  have hc : (∫ x, density a x * c ∂angular) = c := by
    rw [integral_mul_const,density_total,one_mul]
  change ((∫ x, density a x * duo F t (v+u) x ∂angular) +
    (∫ x, density a x * duo F t (v-u) x ∂angular))/2 = _ + c
  rw [← integral_add (hi _ _) (hi _ _),←integral_div]
  unfold response
  erw [←integral_add (hi (displaced F t u) v) (hi _ _),← integral_div]
  conv_rhs => rhs; rw [←hc]
  erw [← integral_add (((hi (displaced F t u) v).add (hi (displaced F t (-u)) v)).div_const 2) ((density_i a).mul_const c)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  unfold c
  simp only [Pi.add_apply]
  linear_combination density a x * duo_shift F t u v x

end Gases.RingGas.Maxwell.Dyadic
