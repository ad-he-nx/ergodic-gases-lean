module

public import Gases.Exterior

@[expose] public section
/-! The cone and saturation properties for the actual lifted flow and
its torus quotients. The cone is given in the global coordinate
trivialization of the tangent bundle. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter
open scoped ContDiff

variable {N : ℕ} {Φ : ℝ → State → State} {P F : ℝ → ℝ → ℝ} {e t k : ℝ}

lemma visits (d : Data P t e) (g : CompleteFlow (vector (metricLog P t e) unitRate) Φ)
    (N : ℕ) (k : ℝ) :
    ∀ᵐ x ∂geoVolume (metricLog P t e) k N,
      ∃ s, descend N Φ s x ∈ exterior (metricLog P t e) N := by
  let F := metricLog P t e
  have act := action_descend (deck_vector d unitRate) g N
  have op : IsOpen {x | ∃ s, descend N Φ s x ∈ exterior F N} := by
    rw [setOf_exists]
    exact isOpen_iUnion (fun s => (exterior_open d N).preimage (Dynamics.TorusAction.atTime act s))
  refine Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le ?_
  apply (ae_map_iff (proj_cont N).measurable.aemeasurable op.measurableSet).mpr
  have ha : ∀ᵐ p ∂spaceVol, radius e p.1.1 p.1.2 ≠ 1/4 :=
    Measure.quasiMeasurePreserving_fst.ae (boundary_null d.scale.1)
  filter_upwards [ae_restrict_of_ae ha] with p hp
  let q := ray F unitRate (fun r => Φ r p)
  have he : radius e (q.x 0) (q.y 0) ≠ 1/4 := by simpa [q,ray,g.start] using! hp
  have hg (z : ℝ) : Geodesic F q z := is_geodesic (log_smooth d) (g.motion p z)
  obtain ⟨s,hs⟩ := negative_visit d hg he
  refine ⟨s,?_⟩
  rw [proj_flow (deck_vector d unitRate) g]
  exact ⟨Φ s p,hs,rfl⟩

lemma frame_continuous (h : Smooth₂ F) :
    Continuous (fun z : State × State => contact F z.1 z.2) ∧
    Continuous (fun z : State × State => quadratic F z.1 z.2) := by
  have f : Continuous (fun z : State × State => scale F z.1) :=
    continuous_exp.comp ((show Continuous (asMap F) from h.continuous).comp continuous_fst.fst)
  have x : Continuous (fun z : State × State => X F z.1) :=
    (show Continuous (asMap (gradX F)) from (smooth_X h).continuous).comp continuous_fst.fst
  have y : Continuous (fun z : State × State => Y F z.1) :=
    (show Continuous (asMap (gradY F)) from (smooth_Y h).continuous).comp continuous_fst.fst
  unfold contact quadratic J R
  constructor <;> fun_prop

lemma frame_periodic (h : Smooth₂ F) {v : Point} (p : Function.Periodic (asMap F) v)
    (u : State) :
    Function.Periodic (fun z : State => (contact F z u,J F z u,R F z u)) (v,0) := by
  obtain ⟨x,y⟩ := periodic_partial h p
  intro z
  simp only [contact,scale,J,R,X,Y,Prod.fst_add,Prod.snd_add,add_zero,x _,y _,p _]

lemma frame_deck (d : Data P t e) (u : State) :
    let F := metricLog P t e
    Deck (fun z : State => (contact F z u,J F z u,R F z u)) :=
  ⟨frame_periodic (log_smooth d) (log_x P t e) u,frame_periodic (log_smooth d) (log_y P t e) u,
    fun z => by simp [contact,scale,J,R,X,Y]⟩

def frameInv (F : ℝ → ℝ → ℝ) (p : State) (a b c : ℝ) : State :=
  let x := speed F p * (cos p.2 * a - sin p.2 * b)
  let y := speed F p * (sin p.2 * a + cos p.2 * b)
  ((x,y),c-X F p*y+Y F p*x)

theorem frame_onto (F : ℝ → ℝ → ℝ) (p : State) (a b c : ℝ) :
    let u := frameInv F p a b c
    contact F p u = a ∧ J F p u = b ∧ R F p u = c := by
  have := Real.exp_pos (asMap F p.1)
  simp only [frameInv,contact,J,R,scale,speed,exp_neg]
  refine ⟨?_,?_,?_⟩
  · field_simp
    linear_combination a * cos_sq_add_sin_sq p.2
  · field_simp
    linear_combination b * cos_sq_add_sin_sq p.2
  · ring

/-- This record collects the geometric conclusions. It contains no
ergodicity hypothesis or conclusion. -/
structure GeometricConclusions (F : ℝ → ℝ → ℝ) (Φ : ℝ → State → State) : Prop where
  smooth : Smooth₂ F
  field_smooth : ContDiff ℝ ∞ (vector F unitRate)
  periods : Deck (vector F unitRate)
  flow : TangentFlow (vector F unitRate) Φ
  frame : Continuous (fun z : State × State => contact F z.1 z.2) ∧
    Continuous (fun z : State × State => quadratic F z.1 z.2)
  equivariant : ∀ u, Deck (fun z : State => (contact F z u,J F z u,R F z u))
  normal : ∀ p, contact F p (vector F unitRate p) = 1
  invariant : ∀ p v s, contact F (Φ s p) (liftT Φ p v s) = contact F p v
  strict : ∀ p v, v ≠ 0 → contact F p v = 0 → 0 ≤ quadratic F p v →
    ∀ s, 0 < s → p ∈ outside F → Φ s p ∈ outside F →
      0 < quadratic F (Φ s p) (fderiv ℝ (Φ s) p v)
  action : ∀ N, TorusAction (descend N Φ)
  open_set : ∀ N, IsOpen (exterior F N)
  connected : ∀ N, IsPathConnected (exterior F N)
  preimage : ∀ N p, proj N p ∈ exterior F N ↔ p ∈ outside F
  preserves : ∀ (N : ℕ) [Fact (0 < side N)] (k : ℝ), 0 < k →
    Dynamics.Preserves (geoVolume F k N) (descend N Φ)
  saturation : ∀ (N : ℕ) (k : ℝ), ∀ᵐ x ∂geoVolume F k N, ∃ s, descend N Φ s x ∈ exterior F N

theorem geometry (d : Data P t e) (g : CompleteFlow (vector (metricLog P t e) unitRate) Φ) :
    GeometricConclusions (metricLog P t e) Φ := by
  have h := log_smooth d
  have per := deck_vector d unitRate
  have tg := tangent_flow per (vector_smooth h unit_smooth) g
  exact ⟨h,vector_smooth h unit_smooth,per,tg,frame_continuous h,frame_deck d,
    transverse _,contact_preserved h tg,fun p v hv hc hi s hs ha hb =>
      (flow_cone d tg p v hv hc hi s hs ha hb).2,
    action_descend per g,exterior_open d,exterior_connected d,outside_iff d,
    fun _ _ _ hk => geo_preserves d hk tg,visits d g⟩

end Gases.Surface
