module

public import Gases.Temper
public import Gases.FiberFrame

@[expose] public section
/-! Separating and scaling the two normal directions. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ : ℝ} {p v w : State}

lemma ordered_all (d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (dir : σ^2 = 1) (p : State) (J D : ℝ → ℝ)
    (eq : ∀ s, BG.Field (orbitK (metricLog P t e) Φ p σ) J D s) :
    BG.Ordered (orbitK (metricLog P t e) Φ p σ) J D := by
  intro a b ab ha hb
  rcases ab.eq_or_lt with rfl|ab
  · exact le_rfl
  have geo := actual_geo g.smooth g.flow.toCompleteFlow p dir
  exact BG.cone_nondecreasing ab (along_cont d geo) ha hb
    (crossing_segments d geo a b) (fun s _ => eq s)

lemma start_strict (g : GeometricConclusions F Φ) (dir : σ^2 = 1)
    (hp : p ∈ outside F) (hv : ‖v‖ = 1) (cv : contact F p v = 0)
    (sv : Stays F Φ p v σ) : σ * quadratic F p v < 0 := by
  let k := orbitK F Φ p σ
  have hn : v ≠ 0 := by intro e; simp [e] at hv
  have k0 : k 0 < 0 := by
    simp only [k,orbitK,mul_zero,g.flow.start]
    exact hp
  have a : Continuous k := (gaussian_continuous g.smooth).comp
    (g.flow.joint.comp ((continuous_const.mul continuous_id).prodMk continuous_const)).fst
  have H := (a.continuousAt (x := 0)).eventually (gt_mem_nhds k0)
  obtain ⟨b,hb,hb'⟩ := ((H.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have B : 0 < b := hb'
  have eq := actual_field g.smooth g.flow p v dir
  have hdn : 0 < (transD F Φ p v σ 0)^2 - k 0*(transJ F Φ p v σ 0)^2 := by
    have e : Φ 0 = id := funext g.flow.start
    simp only [transD,transJ,mul_zero,liftT,e,id_eq,fderiv_id,ContinuousLinearMap.id_apply,
      mul_pow,dir,one_mul]
    rcases nonzero_frame F p hn cv with H|H
    · exact sub_pos.mpr ((mul_neg_of_neg_of_pos k0 (sq_pos_of_ne_zero H)).trans_le (sq_nonneg _))
    · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg k0.le (sq_nonneg _)).trans_lt
        (sq_pos_of_ne_zero H))
  have up := BG.grows_right (BG.product_deriv (eq 0)) hdn
  obtain ⟨s,hs,hs',hs0⟩ := (up.and ((H.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT B))).exists
  rw [← qtime_zero g]
  exact lt_of_lt_of_le hs (sv s hs0.1.le hs'.le)

structure Opposite (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p v w : State) (σ : ℝ) : Prop where
  cv : contact F p v = 0
  cw : contact F p w = 0
  neg : σ * quadratic F p v < 0
  pos : 0 < σ * quadratic F p w
  stable : Stays F Φ p v σ
  other : ∀ s, 0 ≤ s → orbitK F Φ p σ s ≤ 0 → 0 ≤ qtime F Φ p w σ s

lemma opposite_exists (d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (dir : σ^2 = 1) (hp : p ∈ outside (metricLog P t e)) :
    ∃ v w, ‖v‖ = 1 ∧ Opposite (metricLog P t e) Φ p v w σ := by
  have dir' : (-σ)^2 = 1 := by rw [neg_sq,dir]
  obtain ⟨v,hv,cv,sv⟩ := limit_direction g hp (fun v => qtime_mono d g dir v)
  obtain ⟨w,hw,cw,sw⟩ := limit_direction g hp (fun w => qtime_mono d g dir' w)
  have wp := start_strict g dir' hp hw cw sw
  rw [neg_mul,neg_lt_zero] at wp
  refine ⟨v,w,hv,cv,cw,start_strict g dir hp hv cv sv,wp,sv,?_⟩
  intro s hs hi
  have h0 : orbitK (metricLog P t e) Φ p σ 0 ≤ 0 := by
    rw [orbitK,mul_zero,g.flow.start]
    exact le_of_lt hp
  exact (wp.le.trans_eq (qtime_zero g p w σ).symm).trans (qtime_mono d g dir w hs h0 hi)

lemma qtime_scale (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p v : State) (σ s a : ℝ) :
    qtime F Φ p (a • v) σ s = a^2 * qtime F Φ p v σ s := by
  simp only [qtime_eq,liftT,map_smul,quadratic,J,R,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma trans_sum (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p v w : State) (σ : ℝ) :
    transJ F Φ p v σ + transJ F Φ p w σ = transJ F Φ p (v+w) σ ∧
    transD F Φ p v σ + transD F Φ p w σ = transD F Φ p (v+w) σ := by
  constructor <;> funext u <;>
    simp only [Pi.add_apply,transJ,transD,liftT,map_add,J,R,Prod.fst_add,Prod.snd_add] <;> ring

lemma contact_scale_zero (a : ℝ) (cv : contact F p v = 0) : contact F p (a • v) = 0 := by
  rw [← mul_zero a,← cv]
  simp only [contact,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma contact_add_zero (cv : contact F p v = 0) (cw : contact F p w = 0) :
    contact F p (v+w) = 0 := by
  simp only [contact,Prod.fst_add,Prod.snd_add] at *
  linarith

end Gases.Surface
