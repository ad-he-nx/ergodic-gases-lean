module

public import Gases.Models

public import Gases.FiberSweep
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section
/-! Specular dynamics in the physical interval coordinates. Locally at any
time there is a lift based in the closed physical square with precisely the
outgoing velocity. In the interior this lift obeys Hamilton's equations
without any folding. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory Filter Dynamics
open Cap (Path)

variable {P : ℝ → ℝ → ℝ} {e t : ℝ} {Φ : ℝ → State → State}

def wallPath (d : Data P t e) (g : Mech (metricLog P t e) wallK Φ) (x : IntervalSpace) :
    Path where
  x s := (wallProject d ((reflection_respects d g).flow s x)).1.1
  y s := (wallProject d ((reflection_respects d g).flow s x)).1.2
  u s := (wallProject d ((reflection_respects d g).flow s x)).2.1
  v s := (wallProject d ((reflection_respects d g).flow s x)).2.2

def foldedPath (q : Path) : Path where
  x := wallFold ∘ q.x
  y := wallFold ∘ q.y
  u s := wallVel (q.x s) (q.u s)
  v s := wallVel (q.y s) (q.v s)

lemma fold_wallPath (d : Data P t e) (g : Mech (metricLog P t e) wallK Φ) (p : State) :
    wallPath d g (wallClass p) = foldedPath (unfoldInterval (metricLog P t e) Φ p) := by
  unfold wallPath
  simp only [wall_move d g]
  rfl

lemma wall_based (d : Data P t e) (g : Mech (metricLog P t e) wallK Φ) (x : IntervalSpace)
    (s : ℝ) :
    let q := wallPath d g x
    ∃ r : Path, Hamilton (fun a b => -(W a + W b + V P t e a b)) (1/2) r s ∧
      q = foldedPath r ∧ q.x s = r.x s ∧ q.y s = r.y s ∧ q.u s = r.u s ∧ q.v s = r.v s := by
  let a := (reflection_respects d g).flow
  let z := wallProject d (a s x)
  let p := Φ (-s) (wallLift z)
  have he : Φ s p = wallLift z := by simp [p,g.action,g.start]
  have hx : wallClass p = x := by
    have H : wallClass p = a (-s) (wallRestore z) := by
      unfold a wallRestore wallClass p
      rw [Respects.flow_mk,proj_flow (deck_vector d _) g]
    rw [H]
    unfold z a
    rw [wallProject_left,Respects.flow_add,neg_add_cancel,Respects.flow_zero]
  let r := unfoldInterval (metricLog P t e) Φ p
  have hm : momentum (metricLog P t e) wallK (wallLift z) = z.2 := by
    have hz : z ∈ intervalShell (V P t e) := wallProject_mem d _
    have E : Mechanics.norm2 z.2 = amplitude wallK (asMap (metricLog P t e) z.1)^2 := by
      rw [amplitude,div_pow,←exp_sq,show wallK^2 = 1/2 by exact sq_sqrt (by norm_num)]
      change _ = A P t e z.1.1 z.1.2 / _
      linarith [hz.2.2.2.2,total_potential P t e z.1.1 z.1.2]
    exact recover_polar _ E (div_pos (exp_pos _) wall_pos)
  refine ⟨r,unfolded_hamilton d g p s,?_,?_,?_,?_,?_⟩
  · rw [←hx,fold_wallPath]
  · change z.1.1 = (Φ s p).1.1
    rw [he]; rfl
  · change z.1.2 = (Φ s p).1.2
    rw [he]; rfl
  · change z.2.1 = (momentum (metricLog P t e) wallK (Φ s p)).1
    rw [he,hm]
  · change z.2.2 = (momentum (metricLog P t e) wallK (Φ s p)).2
    rw [he,hm]

lemma interior_lift {f m : ℝ → ℝ} {s : ℝ} (hf : ContinuousAt f s)
    (h : ¬atWall (wallFold (f s))) (e : wallFold (f s) = f s) :
    wallFold ∘ f =ᶠ[𝓝 s] f ∧ (fun t => wallVel (f t) (m t)) =ᶠ[𝓝 s] m := by
  have a : f s ∈ Icc 0 π := e ▸ fold_range (f s)
  rw [e] at h
  have b : f s ∈ Ioo 0 π := ⟨a.1.lt_of_ne (fun he => h (.inl he.symm)),
    a.2.lt_of_ne (fun he => h (.inr he))⟩
  have ne := hf.eventually (isOpen_Ioo.mem_nhds b)
  exact ⟨ne.mono (fun _ hx => fold_id (Ioo_subset_Icc_self hx)),
    ne.mono (fun _ hx => if_pos (sin_pos_of_mem_Ioo hx))⟩

/- The measured velocity is the right derivative. At a wall it is the
negative of the incoming velocity. Away from the wall the velocity is
continuous, even if the other particle is reflecting at that instant. -/

lemma fold_law {f m : ℝ → ℝ} {s : ℝ}
    (h : HasDerivAt f (m s) s) (c : ContinuousAt m s)
    (e : wallFold (f s) = f s) (a : wallVel (f s) (m s) = m s) :
    reflectionLaw (wallFold ∘ f) (fun u => wallVel (f u) (m u)) s := by
  have hw := wallVel_inward (f s) (m s)
  rw [a] at hw
  unfold reflectionLaw
  simp only [Function.comp_apply,a]
  by_cases b : atWall (wallFold (f s))
  · refine ⟨?_,fun _ => ?_,fun hn => (hn b).elim⟩
    · rcases b with b|b
      · simpa only [abs_of_nonneg (hw.1 b)] using! ((specular h).1 b).2
      · simpa only [abs_of_nonpos (hw.2 b),neg_neg] using! ((specular h).2 b).2
    · rcases b with b|b
      · simpa only [abs_of_nonneg (hw.1 b)] using! ((specular h).1 b).1
      · simpa only [abs_of_nonpos (hw.2 b)] using! ((specular h).2 b).1
  · obtain ⟨hx,hu⟩ := interior_lift (m := m) h.continuousAt b e
    have d := h.congr_of_eventuallyEq hx
    exact ⟨d.hasDerivWithinAt,fun hb => (b hb).elim,fun _ => ⟨d,c.congr hu.symm⟩⟩

theorem physical_reflections (d : Data P t e) (g : Mech (metricLog P t e) wallK Φ)
    (x : IntervalSpace) (s : ℝ) :
    let q := wallPath d g x
    reflectionLaw q.x q.u s ∧ reflectionLaw q.y q.v s := by
  obtain ⟨r,h,e,hx,hy,hu,hv⟩ := wall_based d g x s
  dsimp only
  rw [e] at hx hy hu hv ⊢
  have dx : HasDerivAt r.x (r.u s) s := by simpa using! h.dx
  have dy : HasDerivAt r.y (r.v s) s := by simpa using! h.dy
  exact ⟨fold_law dx h.du.continuousAt hx hu,fold_law dy h.dv.continuousAt hy hv⟩

theorem physical_interior (d : Data P t e) (g : Mech (metricLog P t e) wallK Φ)
    (x : IntervalSpace) (s : ℝ) :
    let q := wallPath d g x
    ¬atWall (q.x s) → ¬atWall (q.y s) →
      Hamilton (fun a b => -(W a + W b + V P t e a b)) (1/2) q s := by
  obtain ⟨r,h,e,hx,hy,hu,hv⟩ := wall_based d g x s
  dsimp only
  intro bx by'
  rw [e] at hx hy hu hv bx by' ⊢
  obtain ⟨ex,eu⟩ := interior_lift (m := r.u) h.dx.continuousAt bx hx
  obtain ⟨ey,ev⟩ := interior_lift (m := r.v) h.dy.continuousAt by' hy
  constructor
  · rw [hu]; exact h.dx.congr_of_eventuallyEq ex
  · rw [hv]; exact h.dy.congr_of_eventuallyEq ey
  · rw [hx,hy]; exact h.du.congr_of_eventuallyEq eu
  · rw [hx,hy]; exact h.dv.congr_of_eventuallyEq ev
  · rw [hx,hy,Cap.Path.w,hu,hv]; exact h.energy

lemma finite_contacts {f u : ℝ → ℝ} (h : ∀ s, HasDerivAt f (u s) s)
    (r : ∀ s, atWall (wallFold (f s)) → wallVel (f s) (u s) ≠ 0) {K : Set ℝ}
    (c : IsCompact K) : (K ∩ {s | atWall (wallFold (f s))}).Finite := by
  simp only [atWall_fold] at r ⊢
  have hc : Continuous (fun s => sin (f s)) :=
    continuous_iff_continuousAt.mpr fun s => (h s).sin.continuousAt
  refine (c.inter_right (isClosed_eq hc continuous_const)).finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro s hs
  rw [Filter.inf_principal_eq_bot]
  have hx : cos (f s) ≠ 0 := by
    intro e
    have H := sin_sq_add_cos_sq (f s)
    rw [hs.2,e] at H
    norm_num at H
  have hu : u s ≠ 0 := mt (wallVel_zero (f s) (u s)).mpr (r s hs.2)
  have he := (h s).sin.eventually_ne (c := 0) (mul_ne_zero hx hu)
  exact he.mono (fun _ he hm => he hm.2)

theorem physical_finite_contacts (d : Data P t e) (g : Mech (metricLog P t e) wallK Φ) :
    ∀ᵐ x ∂intervalMeasure, ∀ K : Set ℝ, IsCompact K →
      (K ∩ {s | atWall ((wallPath d g x).x s) ∨ atWall ((wallPath d g x).y s)}).Finite := by
  filter_upwards [regular_wall_ae d g] with x hx K c
  let p := wallLift (wallProject d x)
  have he : x = wallClass p := (wallProject_left d x).symm
  let q := unfoldInterval (metricLog P t e) Φ p
  have H (s : ℝ) : (atWall ((foldedPath q).x s) →
      ¬atWall ((foldedPath q).y s) ∧ (foldedPath q).u s ≠ 0) ∧
      (atWall ((foldedPath q).y s) → (foldedPath q).v s ≠ 0) := by
    have h := hx s
    rw [he,wall_move d g] at h
    exact h
  have hx' (s : ℝ) : HasDerivAt q.x (q.u s) s := by
    simpa only [show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] using! (unfolded_hamilton d g p s).dx
  have hy' (s : ℝ) : HasDerivAt q.y (q.v s) s := by
    simpa only [show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] using! (unfolded_hamilton d g p s).dy
  have X := finite_contacts hx' (fun s hs => ((H s).1 hs).2) c
  have Y := finite_contacts hy' (fun s hs => (H s).2 hs) c
  rw [he,fold_wallPath]
  exact ((X.union Y).subset fun s hs => hs.2.elim
    (fun h => Or.inl ⟨hs.1,h⟩) (fun h => Or.inr ⟨hs.1,h⟩))

end Gases.Surface
