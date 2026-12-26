module

public import Gases.Orbit

@[expose] public section
/-! No recurrence is required for the existence of the two opposite
invariant cone directions. The limiting construction uses unit vectors
with a vertical terminal condition at successively later returns. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
variable {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t σ : ℝ} {p v : State}

def qtime (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p v : State) (σ s : ℝ) :=
  transJ F Φ p v σ s * transD F Φ p v σ s

lemma qtime_eq (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) (p v : State) (σ s : ℝ) :
    qtime F Φ p v σ s = σ * quadratic F (Φ (σ*s) p) (liftT Φ p v (σ*s)) := by
  unfold qtime transJ transD quadratic
  ring

lemma qtime_zero (g : GeometricConclusions F Φ) (p v : State) (σ : ℝ) :
    qtime F Φ p v σ 0 = σ * quadratic F p v := by
  have eq : Φ 0 = id := funext g.flow.start
  simp only [qtime_eq,mul_zero,liftT,eq,id_eq,fderiv_id,ContinuousLinearMap.id_apply]

lemma qtime_mono (d : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (dir : σ^2 = 1) (v : State) {a b : ℝ} (ab : a ≤ b)
    (ha : orbitK (metricLog P t e) Φ p σ a ≤ 0)
    (hb : orbitK (metricLog P t e) Φ p σ b ≤ 0) :
    qtime (metricLog P t e) Φ p v σ a ≤ qtime (metricLog P t e) Φ p v σ b := by
  rcases ab.eq_or_lt with rfl|ab
  · exact le_rfl
  have geo := actual_geo g.smooth g.flow.toCompleteFlow p dir
  exact BG.cone_nondecreasing ab (along_cont d geo) ha hb
    (crossing_segments d geo a b) (fun s _ => actual_field g.smooth g.flow p v dir s)

lemma final_vertical (g : GeometricConclusions F Φ) (p : State) (σ b : ℝ) :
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
  ∀ s, 0 ≤ s → orbitK F Φ p σ s ≤ 0 → qtime F Φ p v σ s ≤ 0

theorem limit_direction (g : GeometricConclusions F Φ)
    (hp : p ∈ outside F) (mono : ∀ (v : State) {a b : ℝ}, a ≤ b →
      orbitK F Φ p σ a ≤ 0 → orbitK F Φ p σ b ≤ 0 →
      qtime F Φ p v σ a ≤ qtime F Φ p v σ b) :
    ∃ v : State, ‖v‖ = 1 ∧ contact F p v = 0 ∧ Stays F Φ p v σ := by
  let E := {s : ℝ | 0 ≤ s ∧ orbitK F Φ p σ s ≤ 0}
  have oi : orbitK F Φ p σ 0 < 0 := by
    rw [orbitK,mul_zero,g.flow.start]
    exact hp
  let z : E := ⟨0,le_rfl,oi.le⟩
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

end Gases.Surface
