module

public import Gases.FiberStart
public import Gases.FiberReturn
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
/-! Compact control of the tangent at the end of one negative-curvature
window. The recurrence blocks can use a closed direction condition. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter

variable {F : ℝ → ℝ → ℝ} {Φ : ℝ → State → State}
  {p x v : State} {d h ε α r : ℝ}

lemma qtime_joint (g : GeometricConclusions F Φ) (d s : ℝ) :
    Continuous (fun z : State × State => qtime F Φ z.1 z.2 d s) := by
  simp only [qtime_eq,liftT]
  exact continuous_const.mul (g.frame.2.comp
    (((g.flow.diff _).continuous.comp continuous_fst).prodMk
      (((continuous_jacobian g _).comp continuous_fst).clm_apply continuous_snd)))

theorem openStays_closed (g : GeometricConclusions F Φ) (d : ℝ) :
    IsClosed {z : State × State | OpenStays F Φ z.1 z.2 d} := by
  simp only [OpenStays,imp_iff_not_or,not_lt,not_le]
  rw [show {z : State × State | ∀ s, s < 0 ∨
      0 ≤ orbitK F Φ z.1 d s ∨ qtime F Φ z.1 z.2 d s ≤ 0} =
      ⋂ s : ℝ, {z : State × State | s < 0 ∨
      0 ≤ orbitK F Φ z.1 d s ∨ qtime F Φ z.1 z.2 d s ≤ 0} by ext; simp]
  exact isClosed_iInter fun s => isClosed_const.union
    ((isClosed_le continuous_const ((gaussian_continuous g.smooth).comp
      (((g.flow.diff (d*s)).continuous.comp continuous_fst).fst))).union
        (isClosed_le (qtime_joint g d s) continuous_const))

lemma tangent_add_time (g : GeometricConclusions F Φ) (x v : State) (s t : ℝ) :
    liftT Φ (Φ t x) (liftT Φ x v t) s = liftT Φ x v (s+t) := by
  unfold liftT
  rw [←ContinuousLinearMap.comp_apply,←fderiv_comp _ (g.flow.diff _ _) (g.flow.diff _ _)]
  rw [show Φ s ∘ Φ t = Φ (s+t) from funext (g.flow.action s t)]

lemma strict_window_end (g : GeometricConclusions F Φ) (dir : d^2 = 1)
    (hh : 0 ≤ h) (hh' : orbitK F Φ x d h < 0)
    (hv : v ≠ 0) (hc : contact F x v = 0) (a : OpenStays F Φ x v d) :
    qtime F Φ x v d h < 0 := by
  let y := Φ (d*h) x
  let w := liftT Φ x v (d*h)
  have hw : w ≠ 0 := by
    intro e
    have H := g.flow.undo x v (d*h)
    unfold w liftT at e
    rw [e,map_zero] at H
    exact hv H.symm
  have H : Continuous (orbitK F Φ x d) := (gaussian_continuous g.smooth).comp
    (g.flow.joint.comp ((continuous_const.mul continuous_id).prodMk continuous_const)).fst
  have near := (H.continuousAt (x := h)).eventually (gt_mem_nhds hh')
  obtain ⟨s,hs,hh₁⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=h) (s:=Ioi h))).exists
  have h₁ : 0 < s-h := sub_pos.mpr hh₁
  have eq : d*(s-h) + d*h = d*s := by ring
  have ho : Φ (d*(s-h)) y ∈ outside F := by
    unfold y
    rw [g.flow.action,eq]
    exact hs
  have q : qtime F Φ y w d (s-h) ≤ 0 := by
    unfold y w
    rw [qtime_eq,tangent_add_time g,g.flow.action,eq,←qtime_eq]
    exact a s (hh.trans (le_of_lt hh₁)) hs
  rw [qtime_eq]
  exact cone_strict g hh' h₁ dir ho hw ((g.invariant x v _).trans hc) q

theorem Narrow.initial_cone (g : GeometricConclusions F Φ) (a : Narrow F Φ p h α ε r)
    (dir : d^2 = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ closedBall p r, ∀ v : State, ‖v‖ = 1 →
      contact F x v = 0 → OpenStays F Φ x v d →
      ∀ y w, ‖y-x‖ ≤ η → ‖w-v‖ ≤ η → qtime F Φ y w d h ≤ 0 := by
  let B := (closedBall p r ×ˢ sphere (0:State) 1) ∩
    ({z : State × State | contact F z.1 z.2 = 0} ∩ {z | OpenStays F Φ z.1 z.2 d})
  have c : IsCompact B :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).inter_right
      ((isClosed_eq g.frame.1 continuous_const).inter (openStays_closed g d))
  let U := {z : State × State | qtime F Φ z.1 z.2 d h < 0}
  have o : IsOpen U := isOpen_lt (qtime_joint g d h) continuous_const
  have sub : B ⊆ U := by
    rintro ⟨x,v⟩ ⟨⟨hx,hv⟩,cv,qv⟩
    have H := (a.window x hx d dir h ⟨a.width.1.le,le_rfl⟩).trans_lt (neg_neg_of_pos a.width.1)
    have hn : v ≠ 0 := norm_ne_zero_iff.mp ((show ‖v‖ = 1 by simpa using! hv).trans_ne one_ne_zero)
    exact strict_window_end g dir a.width.1.le H hn cv qv
  obtain ⟨η,hη,h⟩ := c.exists_cthickening_subset_open o sub
  refine ⟨η,hη,fun x hx v hv cv qv y w hy hw => ?_⟩
  have hb : (x,v) ∈ B := ⟨⟨hx,by simpa using! hv⟩,cv,qv⟩
  have he : dist (y,w) (x,v) ≤ η := by
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_le hy hw
  exact le_of_lt (h (mem_cthickening_of_dist_le _ _ _ _ hb he))

end Gases.Surface
