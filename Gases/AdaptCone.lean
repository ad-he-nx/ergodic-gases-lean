module

public import Gases.AdaptiveBase
public import Gases.ConePair
public import Gases.MarkedDefs

@[expose] public section
noncomputable section
namespace Gases.Adaptive
open Set Real Pole ODE Topology MeasureTheory Filter Surface Metric
open scoped ENNReal NNReal ContDiff
variable [Mask] {N : ℕ} {F : ℝ → ℝ → ℝ} {e t σ η k ε B h : ℝ}
  {p v w x y : State} {Φ : ℝ → State → State}

lemma qtime_zero (g : Geo F Φ) (p v : State) (σ : ℝ) :
    qtime F Φ p v σ 0 = σ * quadratic F p v := by
  have eq : Φ 0 = id := funext g.flow.start
  simp only [qtime_eq,mul_zero,liftT,eq,id_eq,fderiv_id,ContinuousLinearMap.id_apply]

lemma qtime_mono (_d : General.Symmetric F) (g : Geo F Φ)
    (dir : σ^2 = 1) (v : State) {a b : ℝ} (ab : a ≤ b)
    (ha : orbitU F Φ p σ a < 0)
    (hb : orbitU F Φ p σ b < 0) :
    qtime F Φ p v σ a ≤ qtime F Φ p v σ b := by
  exact g.inc p σ dir _ _ (actual_field g.smooth g.flow p v dir) a b ab ha hb

lemma final_vertical (g : Geo F Φ) (p : State) (σ b : ℝ) :
    ∃ v : State, ‖v‖ = 1 ∧ contact F p v = 0 ∧ qtime F Φ p v σ b = 0 := by
  let z : State := (0,1)
  let r := σ*b
  let w := liftT Φ (Φ r p) z (-r)
  have he : liftT Φ p w r = z := by
    have H := g.flow.undo (Φ r p) z (-r)
    rw [neg_neg,g.flow.action,neg_add_cancel,g.flow.start] at H
    exact H
  have hn : w ≠ 0 := by
    intro e
    rw [e,liftT,map_zero] at he
    exact one_ne_zero (congrArg Prod.snd he.symm)
  refine ⟨‖w‖⁻¹ • w,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [← g.invariant _ _ r,liftT,map_smul,show fderiv ℝ (Φ r) p w = z from he]
    simp [z,contact]
  · rw [qtime_eq,liftT,map_smul,show fderiv ℝ (Φ (σ*b)) p w = z from he]
    simp [z,quadratic,J]

def Stays (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p v : State) (σ : ℝ) :=
  ∀ s, 0 ≤ s → orbitU F Φ p σ s < 0 → qtime F Φ p v σ s ≤ 0

theorem limit_direction (g : Geo F Φ)
    (hp : p ∈ zone F) (mono : ∀ (v : State) {a b : ℝ}, a ≤ b →
      orbitU F Φ p σ a < 0 → orbitU F Φ p σ b < 0 →
      qtime F Φ p v σ a ≤ qtime F Φ p v σ b) :
    ∃ v : State, ‖v‖ = 1 ∧ contact F p v = 0 ∧ Stays F Φ p v σ := by
  let E := {s : ℝ | 0 ≤ s ∧ orbitU F Φ p σ s < 0}
  have oi : orbitU F Φ p σ 0 < 0 := by
    rw [orbitU,mul_zero,g.flow.start]
    exact hp
  let z : E := ⟨0,le_rfl,oi⟩
  let V := {v : State | contact F p v = 0}
  have cl : IsClosed V := isClosed_eq (g.frame.1.comp (continuous_const.prodMk continuous_id))
      continuous_const
  have comp : IsCompact (Metric.sphere (0:State) 1 ∩ V) :=
    (isCompact_sphere _ _).inter_right cl
  let T (s : E) := {v : State | qtime F Φ p v σ s ≤ 0}
  have cls (s : E) : IsClosed (T s) := by
    simp only [T,qtime_eq,liftT]
    exact isClosed_le (continuous_const.mul
      (g.frame.2.comp (continuous_const.prodMk (fderiv ℝ (Φ (σ*s)) p).continuous))) continuous_const
  have ne (u : Finset E) : ((Metric.sphere (0:State) 1 ∩ V) ∩ ⋂ s ∈ u, T s).Nonempty := by
    classical
    obtain ⟨b,_,hb⟩ := Finset.exists_max_image (insert z u) (fun s : E => (s:ℝ))
      (Finset.insert_nonempty _ _)
    obtain ⟨v,hv,cv,ev⟩ := final_vertical g p σ b
    refine ⟨v,⟨by simpa [Metric.mem_sphere] using! hv,cv⟩,mem_iInter₂.mpr ?_⟩
    intro s hs
    exact (mono v (hb s (Finset.mem_insert_of_mem hs))
      s.property.2 b.property.2).trans_eq ev
  obtain ⟨v,⟨hv,cv⟩,hv'⟩ := comp.inter_iInter_nonempty T cls ne
  exact ⟨v,by simpa [Metric.mem_sphere] using! hv,cv,
    fun s hs h => mem_iInter.mp hv' ⟨s,hs,h⟩⟩

lemma ordered_all (_d : General.Symmetric F) (g : Geo F Φ)
    (dir : σ^2 = 1) (p : State) (J D : ℝ → ℝ)
    (eq : ∀ s, BG.Field (orbitK F Φ p σ) J D s) :
    Marked.Ordered (orbitU F Φ p σ) J D := by
  exact g.inc p σ dir J D eq

lemma cone_strict {d : ℝ} (g : Geo F Φ) (hp : p ∈ zone F) (hh : 0 < h)
    (dir : d^2 = 1) (hout : Φ (d*h) p ∈ zone F)
    (hn : v ≠ 0) (cv : contact F p v = 0) (q : qtime F Φ p v d h ≤ 0) :
    d * quadratic F p v < 0 := by
  let σ := d
  change σ ^ 2 = 1 at dir
  let k := orbitK F Φ p σ
  have u0 : orbitU F Φ p σ 0 < 0 := by
    rw [orbitU,mul_zero,g.flow.start]
    exact hp
  have k0 : k 0 < 0 := (lower F Φ p σ 0).trans_lt u0
  have a : Continuous (orbitU F Φ p σ) := g.continuous.comp
    (g.flow.joint.comp ((continuous_const.mul continuous_id).prodMk continuous_const))
  have H := (a.continuousAt (x := 0)).eventually (gt_mem_nhds u0)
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
    (Ioo_mem_nhdsGT hh))).exists
  rw [← qtime_zero g]
  exact lt_of_lt_of_le hs ((g.inc p σ dir _ _ eq s h hs0.2.le hs' hout).trans q)

lemma start_strict (g : Geo F Φ) (dir : σ^2 = 1)
    (hp : p ∈ zone F) (hv : ‖v‖ = 1) (cv : contact F p v = 0)
    (sv : Stays F Φ p v σ) : σ * quadratic F p v < 0 := by
  have u0 : orbitU F Φ p σ 0 < 0 := by
    rw [orbitU,mul_zero,g.flow.start]
    exact hp
  have a : Continuous (orbitU F Φ p σ) := g.continuous.comp
    (g.flow.joint.comp ((continuous_const.mul continuous_id).prodMk continuous_const))
  have H := (a.continuousAt (x := 0)).eventually (gt_mem_nhds u0)
  obtain ⟨b,hb,hb'⟩ := ((H.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have B : 0 < b := hb'
  exact cone_strict g hp B dir hb (by intro e; simp [e] at hv) cv (sv b B.le hb)

structure Opposite (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p v w : State) (σ : ℝ) : Prop where
  cv : contact F p v = 0
  cw : contact F p w = 0
  neg : σ * quadratic F p v < 0
  pos : 0 < σ * quadratic F p w
  stable : Stays F Φ p v σ
  other : ∀ s, 0 ≤ s → orbitU F Φ p σ s < 0 → 0 ≤ qtime F Φ p w σ s

lemma opposite_exists (d : General.Symmetric F) (g : Geo F Φ)
    (dir : σ^2 = 1) (hp : p ∈ zone F) :
    ∃ v w, ‖v‖ = 1 ∧ Opposite F Φ p v w σ := by
  have dir' : (-σ)^2 = 1 := by rw [neg_sq,dir]
  obtain ⟨v,hv,cv,sv⟩ := limit_direction g hp (fun v => qtime_mono d g dir v)
  obtain ⟨w,hw,cw,sw⟩ := limit_direction g hp (fun w => qtime_mono d g dir' w)
  have wp := start_strict g dir' hp hw cw sw
  rw [neg_mul,neg_lt_zero] at wp
  refine ⟨v,w,hv,cv,cw,start_strict g dir hp hv cv sv,wp,sv,?_⟩
  intro s hs hi
  have h0 : orbitU F Φ p σ 0 < 0 := by
    rw [orbitU,mul_zero,g.flow.start]
    exact hp
  exact (wp.le.trans_eq (qtime_zero g p w σ).symm).trans (qtime_mono d g dir w hs h0 hi)


end Gases.Adaptive
