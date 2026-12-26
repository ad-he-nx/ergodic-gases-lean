module

public import Gases.New.RingLeap

@[expose] public section
/-! Consistency and convergence on finite intervals, in either time direction. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
variable [NeZero n]

lemma field_one (hk : Small κ) (p q : State n) :
    ‖field κ p - field κ q‖ ≤ ‖p-q‖ := by
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using! hk.field_lip.dist_le_mul p q

lemma leap_error (hk : Small κ) (h : ℝ) (z p : State n) :
    ‖step κ h z - (h • field κ p + p)‖ ≤
      exp |h| * ‖z-p‖ + h^2 * (3*|κ|) := by
  have eq : step κ h z - (h • field κ p + p) =
      (h • (field κ z - field κ p) + (z-p)) + (h^2 • acc κ z.1,(0 : Vec n)) := by
    ext i <;> simp [step,field] <;> ring
  rw [eq]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    apply (add_le_add_left (mul_le_mul_of_nonneg_left (field_one hk z p) (abs_nonneg h)) _).trans
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)
  · rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (acc_bound ..) (sq_nonneg _)

lemma local_error (hk : Small κ) (t : ℝ) (p : State n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → ∀ z : State n,
      ‖step κ (t*(v-u)) z - flow hk (t*v) p‖ ≤
        exp (|t| *(v-u)) * ‖z-flow hk (t*u) p‖ + B*(v-u)^2 := by
  let γ := fun s : ℝ => flow hk (t*s) p
  let v₀ := fun s => t • field κ (γ s)
  have der (s : ℝ) : HasDerivAt γ (v₀ s) s := by
    simpa only [mul_one] using! ((flow_complete hk).motion p (t*s)).scomp s
      ((hasDerivAt_id' s).const_mul t)
  have C : Continuous γ := continuous_iff_continuousAt.mpr fun s => (der s).continuousAt
  have cv : Continuous v₀ := (show Continuous (fun _ : ℝ => t) from continuous_const).smul (hk.field_lip.continuous.comp C)
  obtain ⟨M,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image cv.norm.continuousOn
  have H (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖v₀ s‖ ≤ M := hm (mem_image_of_mem _ hs)
  have mp := (norm_nonneg _).trans (H 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨t^2 * (3*|κ|) + |t| *M,by positivity,?_⟩
  intro u v hu huv hv z
  have sub : Icc u v ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hu hv
  have h : ∀ s ∈ Icc u v, ‖v₀ s - v₀ u‖ ≤ |t| *M*(v-u) := by
    intro s hs
    have L := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a _ => (der a).hasDerivWithinAt) (fun a ha => H a (sub ha))
      (left_mem_Icc.mpr huv) hs
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.1)] at L
    unfold v₀
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((field_one hk _ _).trans
      (L.trans (mul_le_mul_of_nonneg_left (show s-u ≤ v-u by linarith [hs.2]) mp))) (abs_nonneg _)
  have A (s) : HasDerivAt (fun r => γ r - r • v₀ u) (v₀ s - v₀ u) s := by
    simpa only [one_smul] using! (der s).sub ((hasDerivAt_id' s).smul_const (v₀ u))
  have L := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (A s).hasDerivWithinAt) h (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr huv)] at L
  let w := (t*(v-u)) • field κ (γ u) + γ u
  have E : ‖w - γ v‖ ≤ |t| *M*(v-u)*(v-u) := by
    rw [norm_sub_rev,show γ v - w = γ v - v • v₀ u - (γ u - u • v₀ u) by
      unfold w v₀
      rw [mul_comm t,mul_smul,sub_smul]
      abel]
    exact L
  have R := leap_error hk (t*(v-u)) z (γ u)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr huv)] at R
  rw [←dist_eq_norm]
  apply (dist_triangle _ w _).trans
  rw [dist_eq_norm,dist_eq_norm]
  apply (add_le_add R E).trans
  change _ ≤ exp _ * ‖z - γ u‖ + _
  exact le_of_eq (by ring)


lemma global_error (hk : Small κ) (t : ℝ) (p : State n) :
    ∃ B : ℝ, ∀ N : ℕ, 0 < N →
      ‖(step κ (t*(N:ℝ)⁻¹))^[N] p - flow hk t p‖ ≤ B/(N:ℝ) := by
  obtain ⟨B,hB,R⟩ := local_error hk t p
  refine ⟨B * exp |t|,?_⟩
  intro N hN
  let d := (N:ℝ)⁻¹
  have dn : (N:ℝ) * d = 1 := mul_inv_cancel₀ (by positivity)
  have hd : 0 < d := by unfold d; positivity
  have H (j : ℕ) (hj : j ≤ N) :
      ‖(step κ (t*d))^[j] p - flow hk (t*(j*d)) p‖ ≤
        j*B*d^2*exp (|t| *(j*d)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have le : ((j:ℝ)+1)*d ≤ 1 := by
        apply le_trans _ dn.le
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hd.le
      have L := R (j*d) ((j+1)*d) (by positivity) (by linarith) le ((step κ (t*d))^[j] p)
      rw [show ((j:ℝ)+1)*d - j*d = d by ring] at L
      rw [Function.iterate_succ_apply',Nat.cast_succ]
      apply L.trans
      apply (add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le)
        (le_mul_of_one_le_right (show 0 ≤ B*d^2 by positivity)
          (one_le_exp (show 0 ≤ |t| *((j+1)*d) by positivity)))).trans
      rw [show |t| * ((j+1)*d) = |t| *d + |t| *(j*d) by ring,exp_add]
      exact le_of_eq (by ring)
  have h := H N le_rfl
  rw [dn,mul_one,mul_one] at h
  apply h.trans_eq
  unfold d
  field_simp

theorem leap_limit (hk : Small κ) (t : ℝ) (p : State n) :
    Tendsto (fun N : ℕ => (step κ (t*(N:ℝ)⁻¹))^[N] p) atTop (𝓝 (flow hk t p)) := by
  obtain ⟨B,h⟩ := global_error hk t p
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono h) (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

theorem place_limit (hk : Small κ) (t : ℝ) (z : Space n) :
    Tendsto (fun N : ℕ => place ((leap κ (t*(N:ℝ)⁻¹))^[N] z)) atTop
      (𝓝 (physical hk t (place z))) := by
  obtain ⟨p,hp⟩ := cover_onto (place z)
  rw [←hp,physical_cover]
  simp_rw [leap_iter _ _ _ hp.symm]
  exact (cover_cont.tendsto _).comp (leap_limit hk t p)

end Gases.RingGas
