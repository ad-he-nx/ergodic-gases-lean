module

public import Gases.DisintegrInterval
public import Gases.DisintegrHaar

@[expose] public section
/-! Liouville disintegration and the physical projection for the square
at fixed total momentum and energy. -/
noncomputable section
namespace Gases.Micro
open MeasureTheory Real Set Function Dynamics Surface Mechanics ODE Filter
open Pole hiding rotate
open scoped ENNReal

variable {P : ℝ → ℝ → ℝ} {e t : ℝ}

def squareB (P : ℝ → ℝ → ℝ) (t e : ℝ) (q : Center × Center) :=
  -U_desc (U P t e) q

lemma squareB_pos (P : ℝ → ℝ → ℝ) (t e : ℝ) (q : Center × Center) :
    0 < squareB P t e q := by
  rw [squareB,U_desc,U,neg_neg]
  exact A_pos _ _ _ _ _

lemma squareB_meas (d : Data P t e) : Measurable (squareB P t e) :=
  (U_desc_meas (U_smooth d)).neg

lemma rotate_polar (r θ : ℝ) :
    rotate (polar (r / pairK) θ) = polar r (π/4 - θ) := by
  have eq : 1 / pairK = √2 / 2 := by
    unfold pairK
    rw [div_eq_div_iff (by positivity) (by norm_num),one_mul,← sq,sq_sqrt (by norm_num)]
  rw [show r/pairK = r*(1/pairK) by ring,eq]
  simp only [rotate,polar,cos_sub,sin_sub,sin_pi_div_four,cos_pi_div_four,Prod.mk.injEq]
  constructor <;> ring

def pairParam (Q : Plane) (B : Center × Center → ℝ) (z : (Center × Center) × ℝ) :=
  assemble Q (param 1 B 0 z)

lemma pairParam_meas {B : Center × Center → ℝ} (hB : Measurable B) (Q : Plane) :
    Measurable (pairParam Q B) := (assemble_meas Q).comp (param_meas hB 1 0)

lemma square_param (d : Data P t e) (Q : Plane) (q : Plane) (s : Center) (θ : ℝ) :
    squarePhysical (metricLog P t e) Q (q,θ) s =
      pairParam Q (squareB P t e) (imagePos (q,s),π/4-θ) := by
  have h : squareB P t e (imagePos (q,s)) = A P t e q.1 q.2 := by
    rw [squareB,imagePos,U_desc_positions d,neg_neg]
  simp only [pairParam,assemble,param,h,rH,zero_add,div_one,sqrt_A,combine,
    squarePhysical,momentum,amplitude,asMap,rotate_polar]
  rfl

lemma pairParam_period (Q : Plane) (B : Center × Center → ℝ)
    (f : (Center × Center) × Pair → ℝ≥0∞) (q : Center × Center) :
    Periodic (fun θ => f (pairParam Q B (q,θ))) (2*π) := by
  intro θ
  simp only [pairParam,param,polar,cos_add_two_pi,sin_add_two_pi]

lemma cover_swap {g : State × Center → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g p ∂(spaceVol.restrict (box 2)).prod haar) =
      ∫⁻ z, ∫⁻ θ, g ((z.1,θ),z.2) ∂angle ∂coverBase := by
  have he : spaceVol.restrict (box 2) = (squareAxis.prod squareAxis).prod angle := box_volume _
  have hm : Measurable (fun z : (Plane × Center) × ℝ => g ((z.1.1,z.2),z.1.2)) :=
    hg.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  rw [he,lintegral_prod _ hg.aemeasurable,lintegral_prod _
    (Measurable.lintegral_prod_right' hg).aemeasurable,coverBase,lintegral_prod _
    (Measurable.lintegral_prod_right' (ν := angle) hm).aemeasurable]
  refine lintegral_congr fun q => ?_
  exact lintegral_lintegral_swap (f := fun θ s => g ((q,θ),s))
    (hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem square_raw (d : Data P t e) (Q : Plane) :
    ((spaceVol.restrict (box 2)).prod haar).map
      (fun z => squarePhysical (metricLog P t e) Q z.1 z.2) =
      coverBase univ • ((squareBase.prod angle).map (pairParam Q (squareB P t e))) := by
  have hc := squarePhysical_cont (log_smooth d) Q
  have hw : Measurable (fun z : State × Center =>
      squarePhysical (metricLog P t e) Q z.1 z.2) :=
    (hc.fst.fst.measurable.prodMk hc.fst.snd.measurable).prodMk hc.snd.measurable
  have hp := pairParam_meas (squareB_meas d) Q
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  let g (z : State × Center) := f (squarePhysical (metricLog P t e) Q z.1 z.2)
  let k (z : (Center × Center) × ℝ) := f (pairParam Q (squareB P t e) z)
  have hk : Measurable k := hf.comp hp
  rw [lintegral_map hf hw,lintegral_smul_measure,smul_eq_mul,lintegral_map hf hp]
  change (∫⁻ z, g z ∂(spaceVol.restrict (box 2)).prod haar) =
    coverBase univ * ∫⁻ z, k z ∂squareBase.prod angle
  rw [cover_swap (g := g) (hf.comp hw),lintegral_prod k hk.aemeasurable,
    ← imagePos_haar (Measurable.lintegral_prod_right' hk)]
  refine lintegral_congr fun z => ?_
  simp only [g,square_param d,k]
  exact angle_reflect (pairParam_period Q (squareB P t e) f (imagePos z)) (π/4)

/-- The square probability at total momentum Q is the normalized joint
Liouville shell at (Q,|Q|²/4), on physical positions and momenta. -/
theorem square_microcanonical (d : Data P t e) (Q : Plane) :
    squareMeasure.map (squareProject d Q) =
      Dynamics.normalize (pairShell squareBase (squareB P t e) Q (norm2 Q/4)) := by
  have hm := squareProject_measurable d Q
  have hi := identify_meas TranslateRel
  have hp := (proj_cont 2).measurable
  have hbox : (flat 2).prod haar = ((spaceVol.restrict (box 2)).prod haar).map
      (Prod.map (proj 2) id) := by
    simpa only [Measure.map_id] using!
      Measure.map_prod_map (spaceVol.restrict (box 2)) haar hp measurable_id
  rw [squareMeasure,factorVolume,Measure.map_map hm hi,normalize_map _ (hm.comp hi),hbox,
    Measure.map_map (hm.comp hi) (hp.prodMap measurable_id),
    show (squareProject d Q ∘ identify TranslateRel) ∘ Prod.map (proj 2) id =
      (fun z => squarePhysical (metricLog P t e) Q z.1 z.2)
      from funext (fun z => squareProject_mk d Q z.1 z.2),
    square_raw d Q,normalize_smul _ coverBase_pos (measure_ne_top _ _),
    pairShell,sub_self,shell_zero _ _ (squareB_pos P t e),
    Measure.map_smul,normalize_coeff _ zero_lt_one,
    Measure.map_map (assemble_meas Q) (param_meas (squareB_meas d) 1 0)]
  rfl

  exact (assemble_meas Q).aemeasurable

theorem square_disintegration (d : Data P t e)
    {g : Plane × ℝ × ((Center × Center) × Pair) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a, g (total a.2,pairEnergy (squareB P t e) a,a) ∂squareBase.prod volume) =
      ∫⁻ Q, ∫⁻ E, ∫⁻ a, g (Q,E,a) ∂pairShell squareBase (squareB P t e) Q E :=
  disintegrate_pair_joint (squareB_meas d) hg

end Gases.Micro
