module

public import Gases.Models

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Gases.Global
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-! Equilibration on a growing ring, equations (1)–(2) in the normalized coordinates.
The positions here are arbitrary real lifts. The number of particles is variable. -/
noncomputable section
namespace Gases.RingGas
open Real Set
variable {n : ℕ} {κ : ℝ}

lemma K_eq (κ x : ℝ) : K κ x = κ * sin x * (4 * cos x - 1) := by
  rw [K,sin_two_mul]; ring

@[simp] lemma K_zero (κ : ℝ) : K κ 0 = 0 := by simp [K]
lemma K_swap (κ x y : ℝ) : K κ (x-y) = -K κ (y-x) := by
  rw [K_eq,K_eq,← neg_sub y x,Real.sin_neg,Real.cos_neg]; ring

theorem force_signs (hk : 0 < κ) :
    (∀ x ∈ Ioo (0:ℝ) (arccos (1/4)), 0 < K κ x) ∧
    K κ (arccos (1/4)) = 0 ∧ (∀ x ∈ Ioo (arccos (1/4)) π, K κ x < 0) := by
  have hc : cos (arccos (1/4)) = 1/4 := cos_arccos (by norm_num) (by norm_num)
  have h : arccos (1/4) ∈ Icc (0:ℝ) π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  refine ⟨?_, by rw [K_eq,hc]; ring, ?_⟩
  · intro x hx
    have hπ := hx.2.trans_le h.2
    have hs := strictAntiOn_cos (show x ∈ Icc (0:ℝ) π from ⟨hx.1.le,hπ.le⟩) h hx.2
    rw [K_eq]
    exact mul_pos (mul_pos hk (sin_pos_of_pos_of_lt_pi hx.1 hπ)) (by linarith)
  · intro x hx
    have h0 := h.1.trans_lt hx.1
    have hs := strictAntiOn_cos h (show x ∈ Icc (0:ℝ) π from ⟨h0.le,hx.2.le⟩) hx.1
    rw [K_eq]
    exact mul_neg_of_pos_of_neg (mul_pos hk (sin_pos_of_pos_of_lt_pi h0 hx.2)) (by linarith)

lemma potential_deriv {x : ℝ → ℝ} {v t : ℝ} (hd : HasDerivAt x v t) (κ : ℝ) :
    HasDerivAt (fun s => κ * W (x s)) (-(K κ (x t)) * v) t := by
  convert! (((hd.const_mul 2).cos.sub hd.cos).const_mul κ) using 1
  unfold K
  ring

lemma force_bound (κ x : ℝ) : |K κ x| ≤ 3 * |κ| := by
  rw [K,abs_mul,mul_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sin_le_one (2*x),abs_sin_le_one x]

lemma force_lip (κ x y : ℝ) : |K κ x - K κ y| ≤ 5 * |κ| * |x-y| := by
  rw [K,K,←mul_sub,abs_mul,show 5 * |κ| * |x-y| = |κ| * (5*|x-y|) by ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [sub_sub_sub_comm,←mul_sub]
  apply (abs_sub _ _).trans
  have h := abs_sin_sub_sin_le (2*x) (2*y)
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sin_sub_sin_le x y]

def field (κ : ℝ) (p : State n) : State n := (p.2,acc κ p.1)

def phase (p : State n) := ∑ i, p.1 i

lemma abs_coord (x : Vec n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using! norm_le_pi_norm x i

lemma mean_bound [NeZero n] {u : Vec n} {b : ℝ} (h : ∀ i, |u i| ≤ b) :
    |(n:ℝ)⁻¹ * ∑ i, u i| ≤ b := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [abs_mul,abs_of_pos (inv_pos.mpr hn),inv_mul_le_iff₀ hn]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp)

lemma acc_bound [NeZero n] (κ : ℝ) (x : Vec n) : ‖acc κ x‖ ≤ 3 * |κ| := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact mean_bound (fun j => force_bound κ (x i - x j))

lemma acc_lip [NeZero n] (κ : ℝ) (x y : Vec n) :
    ‖acc κ x - acc κ y‖ ≤ 10 * |κ| * ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,acc,acc,←mul_sub,←Finset.sum_sub_distrib]
  apply mean_bound
  intro j
  apply (force_lip κ (x i - x j) (y i - y j)).trans
  rw [sub_sub_sub_comm (x i) (x j)]
  have he : |x i - y i - (x j - y j)| ≤ ‖x-y‖ + ‖x-y‖ :=
    (abs_sub _ _).trans (add_le_add (abs_coord (x-y) i) (abs_coord (x-y) j))
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 5 * |κ|)).trans_eq (by ring)

variable {γ : ℝ → State n}

lemma motion_iff : Motion κ γ ↔ ∀ t, HasDerivAt γ (field κ (γ t)) t := by
  constructor
  · exact fun h t => (h.dx t).prodMk (h.dv t)
  intro h
  exact ⟨fun t => (ContinuousLinearMap.fst ℝ (Vec n) (Vec n)).hasFDerivAt.comp_hasDerivAt t (h t),
    fun t => (ContinuousLinearMap.snd ℝ (Vec n) (Vec n)).hasFDerivAt.comp_hasDerivAt t (h t)⟩

lemma Motion.x (h : Motion κ γ) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun u => (γ u).1 i) ((γ t).2 i) t := hasDerivAt_pi.mp (h.dx t) i
lemma Motion.v (h : Motion κ γ) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun u => (γ u).2 i) (acc κ (γ t).1 i) t := hasDerivAt_pi.mp (h.dv t) i

lemma sum_acc (κ : ℝ) (x : Vec n) : (∑ i, acc κ x i) = 0 := by
  have e : (∑ i, ∑ j, K κ (x i - x j)) = -(∑ i, ∑ j, K κ (x i - x j)) := by
    conv => lhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => K_swap κ _ _
  simp only [acc,← Finset.mul_sum]
  rw [show (∑ i, ∑ j, K κ (x i - x j)) = 0 by linarith,mul_zero]

lemma const_of_hasDeriv_zero {f : ℝ → ℝ} (h : ∀ s, HasDerivAt f 0 s) (s t : ℝ) :
    f s = f t :=
  is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) s t

theorem Motion.conserve_momentum (h : Motion κ γ) (s t : ℝ) :
    momentum (γ s) = momentum (γ t) := by
  apply const_of_hasDeriv_zero (f := fun a => momentum (γ a)) _ s t
  intro u
  rw [← sum_acc κ (γ u).1]
  exact HasDerivAt.fun_sum (fun i _ => h.v u i)

theorem Motion.phase_eq (h : Motion κ γ) (s t : ℝ) :
    phase (γ s) = phase (γ t) + (s-t)*momentum (γ t) := by
  have h0 (u : ℝ) : HasDerivAt (fun a => phase (γ a)) (momentum (γ t)) u := by
    rw [← h.conserve_momentum u t]
    exact HasDerivAt.fun_sum (fun i _ => h.x u i)
  have e (u : ℝ) : HasDerivAt (fun a => phase (γ a) - a*momentum (γ t)) 0 u := by
    simpa using! (h0 u).sub ((hasDerivAt_id' u).mul_const (momentum (γ t)))
  linarith [const_of_hasDeriv_zero e s t]

lemma pair_exchange (κ : ℝ) (x v : Vec n) :
    (∑ i, ∑ j, -K κ (x i-x j) * (v i-v j)) =
      -2 * (∑ i, ∑ j, K κ (x i-x j)*v i) := by
  have e : (∑ i, ∑ j, K κ (x i-x j)*v j) = -(∑ i, ∑ j, K κ (x i-x j)*v i) := by
    conv => lhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib,← neg_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [K_swap κ (x i)]
  simp only [neg_mul,mul_sub,Finset.sum_neg_distrib,Finset.sum_sub_distrib]
  rw [e]; ring

theorem Motion.conserve_energy (h : Motion κ γ) (s t : ℝ) :
    energy κ (γ s) = energy κ (γ t) := by
  apply const_of_hasDeriv_zero (f := fun a => energy κ (γ a)) _ s t
  intro u
  have hv := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (h.v u i).pow 2)
  have hx := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      potential_deriv ((h.x u i).sub (h.x u j)) κ))
  convert! (hv.div_const 2).add ((hx.const_mul (n:ℝ)⁻¹).div_const 2) using 1
  simp only [Pi.sub_apply]
  rw [pair_exchange κ (γ u).1 (γ u).2]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,acc]
  have e : (∑ i, 2 * (γ u).2 i * ((n:ℝ)⁻¹ * ∑ j, K κ ((γ u).1 i - (γ u).1 j))) =
      2 * (n:ℝ)⁻¹ * ∑ i, ∑ j, K κ ((γ u).1 i - (γ u).1 j) * (γ u).2 i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]; ring
  rw [e]; ring

theorem Motion.conserve_shell (h : Motion κ γ) {t : ℝ} (hm : γ t ∈ shell κ n) (s : ℝ) :
    γ s ∈ shell κ n :=
  ⟨(h.conserve_momentum s t).trans hm.1, (h.conserve_energy s t).trans hm.2⟩

end Gases.RingGas
