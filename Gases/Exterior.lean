module

public import Gases.Volume

@[expose] public section
/-! Connectivity of the negative-curvature region. A point moves away from
the nearest multiple of π to a zero of cosine. Those vertical lines join
through a horizontal line on which the curvature is always negative. -/
noncomputable section
namespace Gases.Surface
open Set Real Pole ODE Topology MeasureTheory
open scoped Interval
def outside (F : ℝ → ℝ → ℝ) : Set State := {p | gaussian F p.1.1 p.1.2 < 0}
def exterior (F : ℝ → ℝ → ℝ) (N : ℕ) := proj N '' outside F

variable {F P : ℝ → ℝ → ℝ} {e t : ℝ} {N : ℕ}

lemma periodic_partial (h : Smooth₂ F) {v : Point} (p : Function.Periodic (asMap F) v) :
    Function.Periodic (asMap (gradX F)) v ∧ Function.Periodic (asMap (gradY F)) v := by
  rw [differential_X h,differential_Y h]
  exact ⟨fun z => congrArg (fun M : Point →L[ℝ] ℝ => M e₁) (shift_df p z),
    fun z => congrArg (fun M : Point →L[ℝ] ℝ => M e₂) (shift_df p z)⟩

lemma periodic_curvature (h : Smooth₂ F) {v : Point} (p : Function.Periodic (asMap F) v) :
    Function.Periodic (asMap (gaussian F)) v := by
  obtain ⟨x,y⟩ := periodic_partial h p
  intro z
  have a := (periodic_partial (smooth_X h) x).1
  have b := (periodic_partial (smooth_Y h) y).2
  have eq (w : Point) : asMap (gaussian F) w =
      -exp (-2*asMap F w) * (asMap (gradX (gradX F)) w + asMap (gradY (gradY F)) w) := rfl
  rw [eq,eq,a z,b z,p z]

lemma curvature_deck (d : Data P t e) :
    Deck (fun p : State => asMap (gaussian (metricLog P t e)) p.1) :=
  ⟨fun z => periodic_curvature (log_smooth d) (log_x P t e) z.1,
    fun z => periodic_curvature (log_smooth d) (log_y P t e) z.1,
    fun z => by simp⟩

lemma outside_iff (d : Data P t e) (N : ℕ) (p : State) :
    proj N p ∈ exterior (metricLog P t e) N ↔ p ∈ outside (metricLog P t e) := by
  constructor
  · rintro ⟨q,hq,eq⟩
    exact ((curvature_deck d).compatible eq).symm.trans_lt hq
  · exact fun hp => ⟨p,hp,rfl⟩

lemma exterior_open (d : Data P t e) (N : ℕ) : IsOpen (exterior (metricLog P t e) N) :=
  proj_open N _ (isOpen_lt ((gaussian_continuous (log_smooth d)).comp continuous_fst) continuous_const)

lemma join_range {B : Set State} {a b : ℝ} {f : ℝ → State} (h : Continuous f)
    (hb : ∀ s ∈ uIcc a b, f s ∈ B) : JoinedIn B (f a) (f b) := by
  have hI := (convex_uIcc (𝕜 := ℝ) a b).isPathConnected ⟨a,left_mem_uIcc⟩
  apply ((hI.joinedIn a left_mem_uIcc b right_mem_uIcc).map h.continuousOn).mono
  rintro _ ⟨s,hs,rfl⟩
  exact hb s hs

lemma far (d : Data P t e) (x y θ : ℝ) (h : cos x = 0 ∨ cos y = 0) :
    ((x,y),θ) ∈ outside (metricLog P t e) := by
  simp only [outside,Set.mem_setOf_eq]
  apply lt_of_not_ge
  intro hk
  have H := ((curvature_locus d x y).mp hk).1
  rcases h with hx|hy <;> simp [*] at H

lemma grid (d : Data P t e) (x y θ : ℝ) (h : cos x = 0) :
    JoinedIn (outside (metricLog P t e)) ((x,y),θ) ((π/2,π/2),0) := by
  have a := join_range (a := y) (b := π/2) (f := fun z => ((x,z),θ)) (by fun_prop)
    (fun z _ => far d x z θ (Or.inl h))
  have b := join_range (a := x) (b := π/2) (f := fun z => ((z,π/2),θ)) (by fun_prop)
    (fun z _ => far d z _ θ (Or.inr cos_pi_div_two))
  have c := join_range (a := θ) (b := 0) (f := fun z => ((π/2,π/2),z)) (by fun_prop)
    (fun z _ => far d _ _ z (Or.inr cos_pi_div_two))
  exact a.trans (b.trans c)

lemma move_choice {x : ℝ} (h : x ∈ Ico (-(π/2)) (π/2)) :
    ∃ b, cos b = 0 ∧ ∀ z ∈ uIcc x b, z ∈ Icc (-(π/2)) (π/2) ∧ x^2 ≤ z^2 := by
  rcases le_total 0 x with hp|hn
  · refine ⟨π/2,cos_pi_div_two,?_⟩
    rw [uIcc_of_le h.2.le]
    exact fun z hz => ⟨⟨h.1.trans hz.1,hz.2⟩,pow_le_pow_left₀ hp hz.1 _⟩
  · refine ⟨-(π/2),by rw [cos_neg,cos_pi_div_two],?_⟩
    rw [uIcc_of_ge h.1]
    intro z hz
    refine ⟨⟨hz.1,hz.2.trans h.2.le⟩,?_⟩
    nlinarith [hz.2]

lemma coord_sq (n : ℤ) (e : ℝ) {z : ℝ} (hz : z ∈ Icc (-(π/2)) (π/2)) :
    localCoord e (z + n*π)^2 = z^2 / e^2 := by
  rw [localCoord,div_pow,sin_add_int_mul_pi]
  rcases Int.even_or_odd n with h|h
  · rw [h.neg_one_zpow,one_mul,arcsin_sin hz.1 hz.2]
  · rw [h.neg_one_zpow,neg_one_mul,arcsin_neg,neg_sq,arcsin_sin hz.1 hz.2]

lemma move (d : Data P t e) (x y θ : ℝ) (h : ((x,y),θ) ∈ outside (metricLog P t e)) :
    JoinedIn (outside (metricLog P t e)) ((x,y),θ) ((π/2,π/2),0) := by
  by_cases hx : cos x = 0
  · exact grid d x y θ hx
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos x (-(π/2))
  rw [show -(π/2)+π = π/2 by ring,zsmul_eq_mul] at hn
  let a := x-n*π
  have eq : a+n*π = x := sub_add_cancel _ _
  obtain ⟨b,hb,hb'⟩ := move_choice hn
  have g := grid d (b+n*π) y θ (by rw [cos_add_int_mul_pi,hb,mul_zero])
  refine JoinedIn.trans ?_ g
  have ini : ((a+n*π,y),θ) = ((x,y),θ) := by rw [eq]
  rw [← ini]
  apply join_range (f := fun z => ((z+n*π,y),θ)) (by fun_prop)
  intro z hz
  obtain ⟨hz',lt⟩ := hb' z hz
  simp only [outside,Set.mem_setOf_eq]
  apply lt_of_not_ge
  intro hk
  obtain ⟨h₁,h₂⟩ := (curvature_locus d (z+n*π) y).mp hk
  have old : cos x * cos y < 0 := by
    have hc : 0 < cos a := (cos_nonneg_of_mem_Icc (Ico_subset_Icc_self hn)).lt_of_ne (by
      intro e
      apply hx
      rw [← eq,cos_add_int_mul_pi,← e,mul_zero])
    rw [cos_add_int_mul_pi,mul_right_comm] at h₁
    rw [← eq,cos_add_int_mul_pi,mul_right_comm]
    exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left h₁ (cos_nonneg_of_mem_Icc hz')) hc
  have rad : radius e x y ≤ radius e (z+n*π) y := by
    unfold radius r2
    rw [← eq,coord_sq n e (Ico_subset_Icc_self hn),coord_sq n e hz']
    exact add_le_add_left (div_le_div_of_nonneg_right lt (sq_nonneg _)) _
  exact (not_lt_of_ge ((curvature_locus d x y).mpr ⟨old,rad.trans h₂⟩)) h

theorem exterior_connected (d : Data P t e) (N : ℕ) :
    IsPathConnected (exterior (metricLog P t e) N) := by
  apply IsPathConnected.image _ (proj_cont N)
  refine ⟨((π/2,π/2),0),far d _ _ _ (Or.inl cos_pi_div_two),?_⟩
  rintro ⟨⟨x,y⟩,θ⟩ h
  exact (move d x y θ h).symm

end Gases.Surface
