module

public import Gases.CommonCover

@[expose] public section
/-! Transfer for arbitrary smooth conformal factors preserving the wall and
half-lattice symmetries. All dynamical hypotheses refer to the geodesic flow. -/
noncomputable section
namespace Gases.General
open Set Real Surface Pole ODE Topology MeasureTheory Filter Dynamics
open scoped NNReal ContDiff ENNReal

variable {F : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {k : ℝ} {N : ℕ}
    {Φ Ψ I S : ℝ → State → State}

structure Symmetric (F : ℝ → ℝ → ℝ) : Prop where
  smooth : Smooth₂ F
  x : Function.Periodic (asMap F) Surface.px
  y : Function.Periodic (asMap F) py
  evenX : ∀ x y, F (-x) y = F x y
  evenY : ∀ x y, F x (-y) = F x y
  diag : Function.Periodic (asMap F) dxπ

lemma deck_vector (d : Symmetric F) (w : ℝ → ℝ) : Deck (vector F w) := by
  refine ⟨vector_period d.smooth _ (d.x),
    vector_period d.smooth _ (d.y),fun z => ?_⟩
  simp [vector,turn]

theorem lifted_flow (d : Symmetric F) (hw : ContDiff ℝ ∞ w) :
    ∃ Φ, CompleteFlow (vector F w) Φ :=
  ((deck_vector d w).controlled (vector_smooth d.smooth hw)).global

lemma mult_deck (d : Symmetric F) (k : ℝ) : Deck (multiplier F k) := by
  constructor <;> intro p <;> simp only [multiplier,Prod.fst_add,d.x _,d.y _,add_zero]

lemma mult_below (d : Symmetric F) (hk : 0 < k) :
    ∃ c > (0:ℝ), ∀ p, c ≤ multiplier F k p := by
  have I : IsCompact (Icc 0 (2*π)) := isCompact_Icc
  have ne : (Icc 0 (2*π)).Nonempty := nonempty_Icc.mpr (by positivity)
  obtain ⟨p,_,hp⟩ := ((I.prod I).prod I).exists_isMinOn ((ne.prod ne).prod ne)
    (mult_cont d.smooth k).continuousOn
  refine ⟨_,show 0 < multiplier F k p from by unfold multiplier; positivity,?_⟩
  intro z
  obtain ⟨q,hq,eq⟩ := (mult_deck d k).representative z
  exact (hp hq).trans_eq eq

theorem clock_identity (d : Symmetric F)
    (hg : CompleteFlow (vector F unitRate) Φ)
    (hm : CompleteFlow (vector F (physicalRate k)) Ψ)
    (x : State) (s : ℝ) :
    Ψ s x = Φ (clock F k (fun u => Ψ u x) s) x := by
  let γ := fun u => Ψ u x
  let τ := clock F k γ
  let v (u : ℝ) (y : State) := multiplier F k (γ u) • vector F unitRate y
  have hF := d.smooth
  obtain ⟨B,hB⟩ := (mult_deck d k).bounded (mult_cont hF _)
  obtain ⟨K,hK⟩ := ((deck_vector d unitRate).controlled (vector_smooth hF unit_smooth)).lip
  have lip (u : ℝ) : LipschitzWith (B*K) (v u) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [NNReal.coe_mul,mul_assoc]
    exact (dist_smul_le _ _ _).trans (mul_le_mul (hB _) (hK.dist_le_mul _ _) dist_nonneg
      (NNReal.coe_nonneg _))
  have g : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hm.motion x u).continuousAt
  have g₁ (u : ℝ) : HasDerivAt γ (v u (γ u)) u := by
    unfold v
    rw [← scaled_vector]
    exact hm.motion x u
  have g₂ (u : ℝ) : HasDerivAt (fun r => Φ (τ r) x) (v u (Φ (τ u) x)) u :=
    (hg.motion x (τ u)).scomp u (clock_deriv hF k g u)
  have he : γ 0 = Φ (τ 0) x := by simp [γ,hm.start,hg.start,τ,clock]
  exact congrFun (ODE_solution_unique_univ (s := fun _ => univ)
    (fun u => (lip u).lipschitzOnWith) (fun u => ⟨g₁ u,trivial⟩)
    (fun u => ⟨g₂ u,trivial⟩) he) s

theorem orbit_clock (d : Symmetric F) (hk : 0 < k)
    (hg : CompleteFlow (vector F unitRate) Φ)
    (hm : CompleteFlow (vector F (physicalRate k)) Ψ)
    (x : State) : ∃ τ : ℝ → ℝ, Differentiable ℝ τ ∧ (∃ c > (0:ℝ), ∀ s, c ≤ deriv τ s) ∧
        Function.Surjective τ ∧ ∀ s, Ψ s x = Φ (τ s) x := by
  let τ := clock F k (fun u => Ψ u x)
  have g : Continuous (fun u => Ψ u x) :=
    continuous_iff_continuousAt.mpr fun u => (hm.motion x u).continuousAt
  have hd : Differentiable ℝ τ := fun s => (clock_deriv d.smooth k g s).differentiableAt
  obtain ⟨c,hc,hl⟩ := mult_below d hk
  have bound (s : ℝ) : c ≤ deriv τ s :=
    (hl _).trans_eq (clock_deriv d.smooth k g s).deriv.symm
  exact ⟨τ,hd,⟨c,hc,bound⟩,Dynamics.clock_onto hd hc bound,clock_identity d hg hm x⟩

theorem descended_orbits (d : Symmetric F) (hk : 0 < k)
    (hg : CompleteFlow (vector F unitRate) Φ)
    (hm : CompleteFlow (vector F (physicalRate k)) Ψ)
    (x : Bundle N) : ∃ τ : ℝ → ℝ, Differentiable ℝ τ ∧ (∃ c > (0:ℝ), ∀ s, c ≤ deriv τ s) ∧
        ∀ s, descend N Ψ s x = descend N Φ (τ s) x := by
  obtain ⟨τ,hτ,hl,_,he⟩ := orbit_clock d hk hg hm (representative N x)
  exact ⟨τ,hτ,hl,fun s => congrArg (proj N) (he s)⟩

lemma density_proj (d : Symmetric F) (k : ℝ) (N : ℕ) (x : State) :
    density F k N (proj N x) = multiplier F k x :=
  (mult_deck d k).compatible (proj_rep _)

lemma density_cont (d : Symmetric F) (k : ℝ) (N : ℕ) :
    Continuous (density F k N) := by
  apply (proj_quot N).continuous_iff.mpr
  rw [Function.comp_def,funext (density_proj d k N)]
  exact mult_cont d.smooth _

theorem reverse_clock (d : Symmetric F) (hk : 0 < k)
    (hg : CompleteFlow (vector F unitRate) Φ)
    (hm : CompleteFlow (vector F (physicalRate k)) Ψ)
    (x : Bundle N) :
    ∃ σ : ℝ → ℝ, (∀ s, HasDerivAt σ ((density F k N (descend N Φ s x))⁻¹) s) ∧
        ∀ s, descend N Φ s x = descend N Ψ (σ s) x := by
  let y := representative N x
  let γ := fun u => Φ u y
  let a := fun u => (multiplier F k (γ u))⁻¹
  let σ := fun s => ∫ u in (0:ℝ)..s, a u
  let v (u : ℝ) (z : State) := a u • vector F (physicalRate k) z
  have hF := d.smooth
  obtain ⟨c,hc,hl⟩ := mult_below d hk
  have bound (u : ℝ) : ‖a u‖ ≤ c⁻¹ := by
    have := hc.trans_le (hl (γ u))
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr this)]
    simpa only [one_div] using! one_div_le_one_div_of_le hc (hl (γ u))
  obtain ⟨K,hK⟩ := ((deck_vector d (physicalRate k)).controlled
    (vector_smooth hF (physical_smooth _))).lip
  have lip (u : ℝ) : LipschitzWith (⟨c⁻¹,by positivity⟩ * K) (v u) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (v u p) (v u q) ≤ (c⁻¹ * (K : ℝ)) * dist p q
    rw [mul_assoc]
    exact (dist_smul_le _ _ _).trans (mul_le_mul (bound _) (hK.dist_le_mul _ _) dist_nonneg
      (by positivity))
  have g : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hg.motion y u).continuousAt
  have ha : Continuous a :=
    ((mult_cont hF k).comp g).inv₀ (fun u => (hc.trans_le (hl _)).ne')
  have dσ (s : ℝ) : HasDerivAt σ (a s) s :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have g₁ (u : ℝ) : HasDerivAt γ (v u (γ u)) u := by
    unfold v a
    rw [scaled_vector,inv_smul_smul₀ (hc.trans_le (hl _)).ne']
    exact hg.motion y u
  have g₂ (u : ℝ) : HasDerivAt (fun r => Ψ (σ r) y) (v u (Ψ (σ u) y)) u :=
    (hm.motion y (σ u)).scomp u (dσ u)
  have he : γ 0 = Ψ (σ 0) y := by simp [γ,hm.start,hg.start,σ]
  have eq := ODE_solution_unique_univ (s := fun _ => univ)
    (fun u => (lip u).lipschitzOnWith) (fun u => ⟨g₁ u,trivial⟩)
    (fun u => ⟨g₂ u,trivial⟩) he
  refine ⟨σ,fun s => ?_,fun s => congrArg (proj N) (congrFun eq s)⟩
  rw [descend,density_proj d]
  exact dσ s

local instance circPos : Fact (0 < 2*π) := ⟨by positivity⟩

section
variable [Fact (0 < side N)]

theorem mechanical_clock (d : Symmetric F) (hk : 0 < k)
    (hg : CompleteFlow (vector F unitRate) Φ)
    (hm : CompleteFlow (vector F (physicalRate k)) Ψ)
    {ν : Measure (Bundle N)} [IsFiniteMeasure ν]
    (hp : Dynamics.Preserves (Dynamics.weighted ν (density F k N))
      (descend N Φ)) :
    Dynamics.ClockChange (Dynamics.weighted ν (density F k N)) ν
      (descend N Φ) (descend N Ψ) := by
  have ag := action_descend (deck_vector d unitRate) hg N
  have am := action_descend (deck_vector d (physicalRate k)) hm N
  have hc := density_cont d k N
  exact ⟨ag.action,am.joint.measurable,
    Dynamics.preserves_clock ag am hc (density_pos _ hk) hp (reverse_clock d hk hg hm),
    ⟨_,hc.measurable.ennreal_ofReal,Filter.Eventually.of_forall
      (fun x => (ENNReal.ofReal_pos.mpr (density_pos _ hk x)).ne'),rfl⟩,
    descended_orbits d hk hg hm⟩

/-- The factor 2k in the density is constant, and the spatial part is A. -/
theorem mechanical_ergodic (d : Symmetric F) (hk : 0 < k)
    (hg : CompleteFlow (vector F unitRate) Φ)
    (hm : CompleteFlow (vector F (physicalRate k)) Ψ)
    {ν : Measure (Bundle N)} [IsFiniteMeasure ν]
    (he : Dynamics.SetErgodic (Dynamics.weighted ν (density F k N))
        (descend N Φ)) : Dynamics.SetErgodic ν (descend N Ψ) :=
  (mechanical_clock d hk hg hm he.1).ergodic he

end

lemma geo_integral (d : Symmetric F) (hk : 0 < k) {H : Bundle N → ℝ} (hc : Continuous H) :
    (∫ x, H x ∂geoVolume F k N) =
    ∫ y in box N, multiplier F k y * H (proj N y) ∂spaceVol := by
  have b := density_cont d k N
  rw [geoVolume,Dynamics.weighted,integral_withDensity_eq_integral_toReal_smul
    b.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _ hk _).le,smul_eq_mul]
  rw [flat_integral (show Continuous (fun x => density F k N x * H x) from b.mul hc)]
  simp only [density_proj d]

section
variable [Fact (0 < side N)]

theorem geo_preserves (d : Symmetric F) (hk : 0 < k)
    (g : TangentFlow (vector F unitRate) Φ) :
    Dynamics.Preserves (geoVolume F k N) (descend N Φ) := by
  haveI : IsFiniteMeasure (geoVolume F k N) :=
    Dynamics.weighted_finite (density_cont d k N) (density_pos _ hk)
  have D := deck_vector d unitRate
  have act := action_descend D g.toCompleteFlow N
  intro s
  have hs := Dynamics.TorusAction.atTime act s
  refine ⟨hs.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro H
  rw [integral_map hs.measurable.aemeasurable H.continuous.aestronglyMeasurable,
    geo_integral d hk (H := fun p => H (descend N Φ s p)) (H.continuous.comp hs),
    geo_integral d hk H.continuous]
  let B (p : Bundle N) := density F k N p * H p
  have eq := domain_integral N D g.toCompleteFlow s B
  rw [integral_image_eq_integral_abs_det_fderiv_smul spaceVol (box_meas N)
    (fun p _ => (g.diff s p).hasFDerivAt.hasFDerivWithinAt)
    (flow_inj g.toCompleteFlow s).injOn] at eq
  simp only [B,density_proj d,smul_eq_mul] at eq
  refine Eq.trans ?_ eq
  apply setIntegral_congr_fun (box_meas N)
  intro p _
  dsimp only
  rw [proj_flow D g.toCompleteFlow,multiplier,multiplier,← liouville d.smooth g p s]
  ring

theorem physical_preserves (d : Symmetric F) (hk : 0 < k)
    (g : TangentFlow (vector F unitRate) Φ)
    (hm : CompleteFlow (vector F (physicalRate k)) Ψ) :
    Dynamics.Preserves (flat N) (descend N Ψ) :=
  (mechanical_clock d hk g.toCompleteFlow hm (geo_preserves d hk g)).invariant

end

lemma flat_ac (d : Symmetric F) (hk : 0 < k) :
    flat N ≪ geoVolume F k N :=
  withDensity_absolutelyContinuous' (density_cont d k N).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (density_pos _ hk x)).ne')

theorem geo_ae_iff [Fact (0 < side N)] (d : Symmetric F) (hk : 0 < k)
    {A : Bundle N → Prop} (h : MeasurableSet {x | A x}) :
    (∀ᵐ x ∂geoVolume F k N, A x) ↔ ∀ᵐ p ∂spaceVol, A (proj N p) := by
  rw [ae_iff,ae_iff]
  exact ⟨fun hp => (flat_null_iff h.compl).mp (flat_ac d hk hp),
    fun hp => withDensity_absolutelyContinuous _ _ ((flat_null_iff h.compl).mpr hp)⟩

theorem smaller_ergodic [Fact (0 < side N)] (d : Symmetric F) (hk : 0 < k)
    (g : TangentFlow (vector F unitRate) Φ)
    (E : SetErgodic (geoVolume F k N) (descend N Φ)) :
    SetErgodic (geoVolume F wallK 1) (descend 1 Φ) := by
  refine ⟨geo_preserves d (N:=1) wall_pos g,?_⟩
  intro A hA hI
  haveI : IsFiniteMeasure (geoVolume F wallK 1) :=
    weighted_finite (density_cont d wallK 1) (density_pos _ wall_pos)
  let B := Hopf.core (descend 1 Φ) A
  have hB : MeasurableSet B := Hopf.core_meas (action_descend (deck_vector d unitRate) g.toCompleteFlow 1) hA
  have eq := Hopf.core_ae (action_descend (deck_vector d unitRate) g.toCompleteFlow 1) hA hI
  have hC := (reduce_cont N).measurable hB
  have hi : ∀ s, ∀ᵐ x ∂geoVolume F k N,
      descend N Φ s x ∈ reduceCover N ⁻¹' B ↔ x ∈ reduceCover N ⁻¹' B := by
    intro s
    apply Eventually.of_forall
    intro x
    obtain ⟨p,rfl⟩ := proj_onto N x
    rw [mem_preimage,mem_preimage,proj_flow (deck_vector d unitRate) g.toCompleteFlow,
      reduce_proj,reduce_proj,← proj_flow (deck_vector d unitRate) g.toCompleteFlow]
    exact Hopf.core_invariant (action_descend (deck_vector d unitRate) g.toCompleteFlow 1) A s _
  rcases E.2 _ hC hi with yes|no
  · left
    have H := (geo_ae_iff d hk (A := fun x => x ∈ reduceCover N ⁻¹' B) hC).mp yes
    simp only [mem_preimage,reduce_proj] at H
    filter_upwards [(geo_ae_iff d wall_pos (A := fun x => x ∈ B) hB).mpr H,eq]
      with x hx q using q.mp hx
  · right
    have H := (geo_ae_iff d hk (A := fun x => x ∉ reduceCover N ⁻¹' B) hC.compl).mp no
    simp only [mem_preimage,reduce_proj] at H
    filter_upwards [(geo_ae_iff d wall_pos (A := fun x => x ∉ B) hB.compl).mpr H,eq]
      with x hx q using fun hf => hx (q.mpr hf)

end Gases.General
