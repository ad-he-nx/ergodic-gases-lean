module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Gases.New.RingShell

@[expose] public section
/-! The radial Jacobian for zero-momentum shells. In dimension n−1 the
ball of squared radius s scales by s^((n−1)/2). We compute the derivative
and a uniform bound on the resulting difference quotients. -/
noncomputable section
namespace Gases.RingGas.Radial
open Set Real Filter Topology MeasureTheory Metric Module
open scoped ENNReal

variable {n : ℕ} {κ : ℝ} {a δ : ℝ}

theorem dimension (n : ℕ) [NeZero n] : finrank ℝ (Hyper n) = n - 1 := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, x i
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum] }
  have surj : Function.Surjective f := by
    intro y
    refine ⟨WithLp.toLp 2 (fun _ => y/(n:ℝ)),?_⟩
    change (∑ _i : Fin n, y/(n:ℝ)) = y
    simp [nsmul_eq_mul, mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by exact_mod_cast NeZero.ne n)]
  have he : f.ker = Hyper n := rfl
  have H := f.finrank_range_add_finrank_ker
  rw [he,LinearMap.range_eq_top.mpr surj,finrank_top,finrank_self,
    finrank_euclideanSpace,Fintype.card_fin] at H
  omega

def powerR (n : ℕ) (s : ℝ) := s ^ (((n:ℝ)-1)/2)

def slopeR (n : ℕ) (s : ℝ) := ((n:ℝ)-1) * s ^ (((n:ℝ)-3)/2)

lemma powerR_eq (n : ℕ) [NeZero n] (ha : 0 ≤ a) :
    √a ^ finrank ℝ (Hyper n) = powerR n a := by
  rw [dimension,sqrt_eq_rpow,← rpow_natCast,← Real.rpow_mul ha,Nat.cast_sub (show 1 ≤ n from NeZero.one_le),
    Nat.cast_one,powerR]
  congr 1
  ring

lemma deriv_powerR (n : ℕ) {s : ℝ} (h : 0 < a+2*s) :
    HasDerivAt (fun t => powerR n (a+2*t)) (slopeR n (a+2*s)) s := by
  unfold powerR slopeR
  convert! (((hasDerivAt_id' s).const_mul 2).const_add a).rpow_const (Or.inl h.ne') using 1
  rw [show ((n:ℝ)-1)/2-1 = ((n:ℝ)-3)/2 by ring]
  ring

def dq (n : ℕ) (a δ : ℝ) := (powerR n (a+2*δ) - powerR n a)/δ

lemma dq_limit (n : ℕ) (ha : 0 < a) :
    Tendsto (dq n a) (𝓝[>] (0:ℝ)) (𝓝 (slopeR n a)) := by
  have H := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (deriv_powerR n (by simpa using! ha : 0 < a+2*0))).2
  simpa only [slope_fun_def_field,sub_zero,mul_zero,add_zero,dq] using! H

def kinetic (κ : ℝ) (x : Positions n) := (n:ℝ) * available κ (lift x)

def factor (n : ℕ) := ((n:ℝ)-1) * (n:ℝ)^(((n:ℝ)-3)/2)

lemma factor_pos (hn : 2 ≤ n) : 0 < factor n := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  exact mul_pos (sub_pos.mpr h) (rpow_pos_of_pos (by linarith) _)

variable [NeZero n]

lemma kinetic_pos (hk : Small κ) (x : Positions n) : 0 < kinetic κ x :=
  mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (available_pos hk _)

lemma kinetic_cont (κ : ℝ) : Continuous (kinetic (n := n) κ) :=
  continuous_const.mul (avail_lift_cont κ)

lemma slope_factor (hk : Small κ) (x : Positions n) :
    slopeR n (kinetic κ x) = factor n * (weight κ x).toReal := by
  unfold slopeR factor kinetic weight
  rw [ENNReal.toReal_ofReal (rpow_pos_of_pos (available_pos hk _) _).le,
    mul_rpow (by positivity) (available_pos hk _).le]
  ring

lemma dq_bound (hk : Small κ) (n : ℕ) [NeZero n] :
    ∃ B : ℝ, 0 < B ∧ ∀ x : Positions n, ∀ δ ∈ Ioc (0:ℝ) 1,
      dq n (kinetic κ x) δ ≤ B := by
  let S := (univ : Set (Positions n)) ×ˢ Icc (0:ℝ) 1
  let g := fun p : Positions n × ℝ => kinetic κ p.1 + 2*p.2
  have hgc : Continuous g := ((kinetic_cont κ).comp continuous_fst).add
    (continuous_const.mul continuous_snd)
  have hg (p : Positions n × ℝ) (hp : p ∈ S) : 0 < g p :=
    add_pos_of_pos_of_nonneg (kinetic_pos hk p.1) (mul_nonneg (by norm_num) hp.2.1)
  have hc : ContinuousOn (fun p => slopeR n (g p)) S :=
    continuousOn_const.mul (hgc.continuousOn.rpow_const (fun p hp => Or.inl (hg p hp).ne'))
  have ne : S.Nonempty := ⟨(0,0),trivial,left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨p,_,maxi⟩ := (isCompact_univ.prod isCompact_Icc).exists_isMaxOn ne hc
  refine ⟨max 1 (slopeR n (g p)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x δ hδ
  let a := kinetic κ x
  have h (t : ℝ) (ht : 0 ≤ t) := deriv_powerR n (a := a)
    (s := t) (add_pos_of_pos_of_nonneg (kinetic_pos hk x) (by positivity))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s => powerR n (a+2*s))
    (fun s => slopeR n (a+2*s)) hδ.1
    (fun z hz => (h z hz.1).continuousAt.continuousWithinAt)
    (fun z hz => h z hz.1.le)
  simp only [mul_zero,add_zero,sub_zero] at he
  exact he.symm.trans_le ((maxi (show (x,t) ∈ S from
    ⟨trivial,ht.1.le,ht.2.le.trans hδ.2⟩)).trans (le_max_right _ _))

end Gases.RingGas.Radial
