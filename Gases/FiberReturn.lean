module

public import Gases.FiberNarrow

@[expose] public section
/-! Pullback of a transverse vector through a long return to a negative
curvature ball. A deck translation may be added after pulling back.
The square root of the negative signed quadratic form expands by at
least exp(h²) on this step. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology Metric Filter

variable {F P : ℝ → ℝ → ℝ} {e t : ℝ} {Φ : ℝ → State → State}
  {p x y v w : State} {d h ε α r T : ℝ} {N : ℕ}

lemma continuous_jacobian (g : GeometricConclusions F Φ) (t : ℝ) :
    Continuous (fderiv ℝ (Φ t)) := by
  obtain ⟨K,hK,b⟩ := geodesic_unit_bounds g
  have hc (s : ℝ) (hs : |s| ≤ 1) : Continuous (fderiv ℝ (Φ s)) := by
    have H : LipschitzWith ⟨K,hK.le⟩ (fderiv ℝ (Φ s)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,dist_eq_norm]
      exact (b _ hs).2.2 x y
    exact H.continuous
  let S := {s | Continuous (fderiv ℝ (Φ s))}
  have add (s u : ℝ) (hs : s ∈ S) (hu : dist u s < 1) : u ∈ S := by
    have e : fderiv ℝ (Φ u) = fun x =>
        (fderiv ℝ (Φ (u-s)) (Φ s x)).comp (fderiv ℝ (Φ s) x) := by
      funext x
      rw [←fderiv_comp x (g.flow.diff _ _) (g.flow.diff _ _)]
      simp only [Function.comp_def,g.flow.action,sub_add_cancel]
    change Continuous (fderiv ℝ (Φ u))
    rw [e]
    exact ((hc _ hu.le).comp (g.flow.diff _).continuous).clm_comp hs
  have cl : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp ?_,?_⟩
    · exact isOpen_iff.mpr (fun x hx =>
        ⟨1,zero_lt_one,fun y hy hy' => hx (add y x hy' (by rwa [dist_comm]))⟩)
    · exact isOpen_iff.mpr fun x hx => ⟨1,zero_lt_one,fun y => add x y hx⟩
  have eq := cl.eq_univ ⟨0,hc 0 (by simp)⟩
  exact show t ∈ S from eq.symm ▸ (mem_univ t)

lemma deck_transport (g : GeometricConclusions F Φ) (hw : proj N w = 0) (s : ℝ)
    (x v : State) :
    let b := Φ (-s) x + w
    let u := liftT Φ x v (-s)
    Φ s b = x+w ∧ liftT Φ b u s = v := by
  have H (z : State) : Φ s (z+w) = Φ s z + w :=
    g.flow.period (v := w) (fun y => g.periods.compatible (by rw [proj_add N,hw,add_zero])) s z
  have hd : fderiv ℝ (Φ s) (Φ (-s) x + w) = fderiv ℝ (Φ s) (Φ (-s) x) := by
    rw [←fderiv_comp_add_right,show (fun z => Φ s (z+w)) = (fun z => Φ s z + w) from funext H]
    exact fderiv_add_const _
  simp only [H,g.flow.action,add_neg_cancel,g.flow.start,liftT,hd,true_and]
  simpa only [neg_neg] using! g.flow.undo x v (-s)

lemma Narrow.outside (a : Narrow F Φ p h α ε r) (g : GeometricConclusions F Φ)
    (hx : x ∈ closedBall p r) : x ∈ Gases.Surface.outside F := by
  have H := (a.window x hx 1 (by norm_num) 0 ⟨le_rfl,a.width.1.le⟩).trans_lt
    (neg_neg_of_pos a.width.1)
  simp only [orbitK,mul_zero,g.flow.start] at H
  exact H

lemma Narrow.negative (a : Narrow F Φ p h α ε r) (hx : x ∈ closedBall p r)
    (hv : v ≠ 0) (dir : d^2 = 1) (cv : contact F x v = 0)
    (qv : qtime F Φ x v d h ≤ 0) : d*quadratic F x v < 0 := by
  have H := (a.cone x hx v hv d dir cv qv).1.2.2.1
  have e := (mul_pos a.margin.1 (norm_pos_iff.mpr hv)).trans H
  exact neg_pos.mp (sqrt_pos.mp e)

lemma Narrow.pull_vector (D : Data P t e) (g : GeometricConclusions (metricLog P t e) Φ)
    (a : Narrow (metricLog P t e) Φ p h α ε r) (dir : d^2 = 1) (ht : 1 ≤ T)
    (hw : proj N w = 0) (hy : y ∈ closedBall p r) (hv : v ≠ 0)
    (cv : contact (metricLog P t e) y v = 0)
    (qv : qtime (metricLog P t e) Φ y v d h ≤ 0)
    (hx : Φ (-(d*T)) y + w ∈ closedBall p r) :
    let F := metricLog P t e
    let x := Φ (-(d*T)) y + w
    let u := liftT Φ y v (-(d*T))
    u ≠ 0 ∧ contact F x u = 0 ∧ qtime F Φ x u d h ≤ 0 ∧
      exp (h*h) * coneSpeed F d y v ≤ coneSpeed F d x u := by
  let F := metricLog P t e
  let x := Φ (-(d*T)) y + w
  let u := liftT Φ y v (-(d*T))
  obtain ⟨step,du⟩ := deck_transport g hw (d*T) y v
  have hn : u ≠ 0 := by
    intro he
    change liftT Φ x u (d*T) = v at du
    rw [he,liftT,map_zero] at du
    exact hv du.symm
  have eq : proj N (y+w) = proj N y := by rw [proj_add,hw,add_zero]
  have frame := (g.equivariant v).compatible eq
  simp only [Prod.mk.injEq] at frame
  have H : contact F x u = 0 := by
    rw [←g.invariant x u (d*T),step,du,frame.1,cv]
  have kT : orbitK F Φ x d T ≤ 0 := by
    have H := (g.preimage N y).mpr (a.outside g hy)
    rw [←eq,g.preimage] at H
    rw [orbitK,step]
    exact le_of_lt H
  have qT : qtime F Φ x u d T = d * quadratic F y v := by
    rw [qtime_eq,step,du,quadratic,quadratic,frame.2.1,frame.2.2]
  have hi := a.window x hx d dir
  have qh := (qtime_mono D g dir u (a.width.2.trans ht)
    ((hi h ⟨a.width.1.le,le_rfl⟩).trans (neg_nonpos.mpr a.width.1.le)) kT).trans_eq qT
  refine ⟨hn,H,qh.trans (a.negative hy hv dir cv qv).le,?_⟩
  have win := BG.interval_gain a.width.1.le a.width.1 a.width.2
    (actual_field g.smooth g.flow x u dir) hi (r := -(2*h))
    (by rw [abs_neg,abs_of_pos (mul_pos (by norm_num) a.width.1)])
  change exp (-(2*h)*(h-0)) * qtime F Φ x u d 0 ≤ qtime F Φ x u d h at win
  rw [qtime_zero g,sub_zero,show -(2*h)*h = -(2*(h*h)) by ring,Real.exp_neg,
    inv_mul_le_iff₀ (exp_pos _)] at win
  have E := win.trans (mul_le_mul_of_nonneg_left qh (exp_pos _).le)
  suffices exp (h*h) * coneSpeed F d y v ≤ coneSpeed F d x u from this
  rw [coneSpeed,coneSpeed,←sqrt_sq (exp_pos (h*h)).le,← Real.sqrt_mul (sq_nonneg _),←exp_sq]
  exact Real.sqrt_le_sqrt (by rw [mul_neg]; exact neg_le_neg E)

end Gases.Surface
