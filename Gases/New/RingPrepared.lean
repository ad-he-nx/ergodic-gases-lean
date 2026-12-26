module

public import Gases.New.RingMetricBalls
public import Gases.New.RingPermutation

@[expose] public section
/-! A label-independent preparation on an empirical Wasserstein ball.
Its probability is exponentially small in N times the time horizon. -/
noncomputable section
namespace Gases.RingGas
open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal
variable {n : ℕ} {κ : ℝ}
variable [NeZero n] {r : ℕ} {ε : ℝ}

lemma strong_start (hr : 1 ≤ r) (hn : 4096*r^5 ≤ n) (hk : Small κ)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ x ∈ shell κ n, ε/3 + ε/10 ≤ observable (cover x) 1 0 ∧
      ∀ t ∈ Icc 0 (duration r), ∀ θ,
        |observable (physical hk t (cover x)) 1 θ| +
        |observable (physical hk t (cover x)) 2 θ| ≤ 5*exp (-t) := by
  obtain ⟨p,hp,he⟩ := walk_mgf (order r)
  obtain ⟨z,hz⟩ := clipped_profile hr hn hε hε' hp
  let T := duration r
  let x := startFrom hk z T
  have h : ∀ s ∈ Icc 0 T, ∀ θ, |mode (free z s).1 1 θ| ≤ 3*ε*exp (-s) := by
    intro s hs θ
    rw [clipped_first hz,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < ε/2)]
    apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
    exact (mul_le_mul_of_nonneg_left (transform_bound hr hp he hs)
      (by positivity : 0 ≤ ε/2)).trans_eq (by ring)
  have hc := free_mode_criterion hk (duration_pos r).le (by positivity : 0 ≤ 3*ε)
    h (fun s _ θ => second_profile hz s θ)
  have hx : ‖x-z‖ ≤ 2*κ*(3*ε) := by
    simpa [x,T] using! hc.1 0 ⟨le_rfl,(duration_pos r).le⟩
  have hz0 : mode z.1 1 0 = ε/2 := by simpa [transform_start hp] using! clipped_first hz 0 0
  have hx' : |mode x.1 1 0 - ε/2| ≤ 2*κ*(3*ε) := by
    rw [← hz0]; simpa using! (mode_error (p := x) (q := z) 1 0).trans
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  refine ⟨x,terminal_in_shell hk (clipped_terminal hz κ),?_,?_⟩
  · rw [observable_cover,Nat.cast_one]
    nlinarith [(abs_le.mp hx').1,mul_le_mul_of_nonneg_right hk.2 hε.le]
  intro t ht θ
  rw [physical_cover,observable_cover,observable_cover,Nat.cast_one,Nat.cast_ofNat]
  have hq : ‖x-x‖ ≤ exp (-2*T) := by simpa using! (exp_pos (-2*T)).le
  exact ((hc.2 x hq t ht).2 θ).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hk.2 hε.le])
      (exp_pos _).le)

def preparation (ε T : ℝ) (x : Gas n) :=
  {q : Gas n | W₁ q x < min (ε/10) (exp (-2*T)) / n / n}

lemma prepared_permutation (σ : Equiv.Perm (Fin n)) (x q : Gas n) (T : ℝ) :
    relabel σ q ∈ preparation ε T x ↔ q ∈ preparation ε T x := by
  simp only [preparation,mem_setOf_eq,W₁_relabel]

theorem prepared (hn : 4096 ≤ n) (hk : Small κ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ (T : ℝ) (x : Gas n), x ∈ level κ n ∧ 0 < T ∧ T^5 ≤ (n:ℝ)^2 ∧
      (n:ℝ)^2 ≤ (131072:ℝ)^2*T^5 ∧ IsOpen (preparation ε T x) ∧
      ENNReal.ofReal (exp (-(120+6*|log ε|)*n*T)) ≤ shellLaw κ n (preparation ε T x) ∧
      shellLaw κ n (preparation ε T x) ≤ ENNReal.ofReal (exp (-(n:ℝ)*T)) ∧
      ∀ p ∈ preparation ε T x, ε/3 ≤ observable p 1 0 ∧
        ∀ t ∈ Icc 0 T, W₁ (physical hk t p) (physical hk t x) ≤ exp (-t) ∧
          ∀ θ, |observable (physical hk t p) 1 θ| + |observable (physical hk t p) 2 θ| ≤
            8*exp (-t) := by
  obtain ⟨r,hr,hN,hu⟩ := choose_order hn
  obtain ⟨x,hx,hb,hm⟩ := strong_start hr hN hk hε hε'
  let a := min (ε/10) (exp (-2*duration r))
  have hl := (duration_bounds hr).1
  have h₀ : 4096*(r:ℝ)^5 ≤ n := by exact_mod_cast hN
  have h₁ : (n:ℝ) < 4096*((r:ℝ)+1)^5 := by exact_mod_cast hu
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hR : (n:ℝ) ≤ 131072*(r:ℝ)^5 := by
    have h : ((r:ℝ)+1)^5 ≤ (2*(r:ℝ))^5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith
  obtain ⟨hlo,hup⟩ := radius_bounds hr hR (Nat.cast_pos.mpr (NeZero.pos n)) hε
  have hn' : 3 ≤ n := by omega
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (min_le_left _ _).trans (by linarith)
  refine ⟨duration r,cover x,(level_cover_iff x).mpr hx,duration_pos r,?_,?_,open_W₁ _ _,?_,?_,?_⟩
  · have h := (duration_bounds hr).2
    linarith [pow_le_pow_left₀ (by positivity) h₀ 2,pow_le_pow_left₀ (duration_pos r).le h 5,
      show 0 ≤ (r:ℝ)^10 by positivity]
  · have h : (r:ℝ)^2 ≤ duration r := by nlinarith
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2,pow_le_pow_left₀ (sq_nonneg _) h 5]
  · apply le_trans _ (W₁_lower hn' hk hx ha ha')
    apply ENNReal.ofReal_le_ofReal
    convert! pow_le_pow_left₀ (exp_pos _).le hlo 3 using 1
    rw [←Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  · exact (W₁_upper hn' hk x ha ha').trans (ENNReal.ofReal_le_ofReal hup)
  intro p hp
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he : W₁ p (cover x) ≤ a := (show W₁ p (cover x) < a/n/n from hp).le.trans
    ((div_le_self (by positivity) hn1).trans (div_le_self ha.le hn1))
  have ht := he.trans (min_le_right _ _)
  constructor
  · have H := mode_W₁ p (cover x) (show 0 < 1 by decide) 0
    rw [Nat.cast_one,one_mul] at H
    linarith [(abs_le.mp H).1,he.trans (min_le_left _ _)]
  intro t h
  constructor
  · exact (empirical_stability hk _ _ h.1).trans
      ((mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans (by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith [h.2])))
  intro θ
  exact (perturb_modes hk _ _ h ht θ).trans (by linarith [hm t h θ])

end Gases.RingGas
